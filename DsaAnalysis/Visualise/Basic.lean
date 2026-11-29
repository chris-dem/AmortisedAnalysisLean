import ProofWidgets.Component.HtmlDisplay
import DsaAnalysis.Basic
import DsaAnalysis.AmortisedComplexity.PotentialMethod
import DsaAnalysis.AmortisedComplexity.BankerMethod

/-! # Visualising runs of a data structure

Pictures, shown in the infoview, of what a sequence of operations does to a `DataStructure`.
Put the cursor on a `#html` command to see its picture.

* `#html D.visualise ops` runs `ops` from `D.start`. For each step it shows the operation, a
  picture of the new state with the change marked, and the step's cost. A chart above the steps
  shows the total cost so far.
* `#html P.visualise ops`, for a `PotentialMethod` or `BankerMethod` `P`, also shows each step's
  amortised cost and the potential (or stored credit) after it, and adds the total amortised
  cost to the chart. A step that breaks `cost + Φ(after) ≤ amortised + Φ(before)` is marked ✗.
  A proved method never has one; the mark is for trying out a potential before proving it, with
  `D.visualise ops (some { φ := …, amort := … })`.

To visualise another data structure, give its state type a `Drawable` instance and its operation
type a `ToString` instance. The `Visualise` namespace has the pieces the existing pictures are
made of: cells, rows of cells, and captions.

Colours come from the editor's theme (VS Code's `--vscode-charts-*` colours), so the pictures
work in light and dark themes.
-/

open ProofWidgets (Html)
open Lean (Json)

namespace Visualise

/-! ### Colours -/

/-- Secondary text: axis labels, captions. -/
def mutedInk : String := "var(--vscode-descriptionForeground, #808080)"
/-- Grid lines, table rules and empty cells. -/
def ruleInk : String := "rgba(128, 128, 128, 0.35)"
/-- A cell holding an element that this step did not touch. -/
def fullInk : String := "rgba(128, 128, 128, 0.6)"
/-- An element this step added. -/
def addedInk : String := "var(--vscode-charts-green, #2ea043)"
/-- An element this step copied or moved. -/
def movedInk : String := "var(--vscode-charts-orange, #d18616)"
/-- An element this step removed. -/
def removedInk : String := "var(--vscode-charts-red, #e5534b)"
/-- The actual-cost series. -/
def costInk : String := "var(--vscode-charts-blue, #3794ff)"
/-- The amortised-cost series. -/
def amortInk : String := "var(--vscode-charts-purple, #b180d7)"

/-! ### Building blocks -/

/-- An HTML element with a style. Style keys are React's camelCase CSS names. -/
def el (tag : String) (style : Json) (children : Array Html := #[]) : Html :=
  .element tag #[("style", style)] children

/-- An SVG element with attributes. Attribute names are React's camelCase names. -/
def svg (tag : String) (attrs : Array (String × Json)) (children : Array Html := #[]) : Html :=
  .element tag attrs children

/-- Kinds of cell in a picture of a state. -/
inductive Cell where
  /-- An unused slot. -/
  | empty
  /-- A slot holding an element. -/
  | full
  /-- An element this step added. -/
  | added
  /-- An element this step copied or moved. -/
  | moved
  /-- An element this step removed, drawn as a dashed outline. -/
  | removed
  deriving BEq, Inhabited

/-- A square cell `size` pixels wide. -/
def Cell.toHtml (c : Cell) (size : ℕ := 16) : Html :=
  let (bg, border) : String × String := match c with
    | .empty => ("transparent", s!"1px solid {ruleInk}")
    | .full => (fullInk, "1px solid transparent")
    | .added => (addedInk, "1px solid transparent")
    | .moved => (movedInk, "1px solid transparent")
    | .removed => ("transparent", s!"1.5px dashed {removedInk}")
  el "div" (json% {width: $(s!"{size}px"), height: $(s!"{size}px"), flexShrink: 0,
    boxSizing: "border-box", borderRadius: "3px", background: $(bg), border: $(border)})

/-- A row of cells, 16 to a line. -/
def row (cs : Array Cell) : Html :=
  el "div" (json% {display: "flex", flexWrap: "wrap", gap: "2px", maxWidth: "286px"})
    (cs.map (·.toHtml))

/-- A key for a caption: a small cell of kind `c`, then `label`. -/
def key (c : Cell) (label : String) : Html :=
  el "span" (json% {display: "inline-flex", alignItems: "center", gap: "4px"})
    #[c.toHtml 10, .text label]

/-- A line of small, muted text under a picture. -/
def caption (parts : Array Html) : Html :=
  el "div" (json% {display: "flex", flexWrap: "wrap", alignItems: "center", columnGap: "12px",
    marginTop: "4px", fontSize: "11px", color: $(mutedInk)}) parts

/-- `value` with a bar `value / max` of 48 pixels after it. -/
def bar (ink : String) (value max : ℕ) : Html :=
  let w := if max = 0 then 0 else value * 48 / max
  el "div" (json% {display: "flex", alignItems: "center", gap: "6px"})
    #[el "span" (json% {minWidth: "2.5em", textAlign: "right"}) #[.text (toString value)],
      el "span" (json% {width: $(s!"{w}px"), height: "6px", borderRadius: "2px",
        background: $(ink)})]

/-! ### Line chart -/

/-- A line on a chart, with its value after each step, starting at step `0`. -/
structure Series where
  name : String
  ink : String
  values : Array ℕ

/-- The smallest of `1, 2, 5, 10, 20, 50, …` that is at least `target`. -/
def niceAbove (target : ℕ) : ℕ :=
  (((List.range 12).flatMap fun k => [1, 2, 5].map (· * 10 ^ k)).find? (· ≥ target)).getD target

/-- Moves `ys` apart so that neighbours are at least `gap` apart, keeping their order. -/
def spreadOut (gap : ℕ) (ys : Array ℕ) : Array ℕ :=
  let order := (Array.range ys.size).qsort fun i j => ys[i]! < ys[j]!
  let (placed, _) := order.foldl (init := (ys, none)) fun (acc, prev) i =>
    let y := match prev with
      | some p => max ys[i]! (p + gap)
      | none => ys[i]!
    (acc.set! i y, some y)
  placed

/-- A line chart of `series` over steps `0, 1, …`. `tips[i]` is the tooltip for step `i`. -/
def lineChart (tips : Array String) (series : Array Series) : Html := Id.run do
  let (W, H, L, R, T, B) := (560, 190, 40, 120, 10, 26)
  let pw := W - L - R
  let ph := H - T - B
  let n := (series.foldl (fun m s => max m s.values.size) 1) - 1
  let top := series.foldl (fun m s => s.values.foldl max m) 0
  let yStep := niceAbove ((top + 3) / 4)
  let yTop := max yStep ((top + yStep - 1) / yStep * yStep)
  let x (i : ℕ) : ℕ := L + i * pw / max n 1
  let y (v : ℕ) : ℕ := T + ph - v * ph / yTop
  let muted := json% {fill: $(mutedInk), fontSize: "10px"}
  let mut out : Array Html := #[]
  -- y grid and labels
  for k in List.range (yTop / yStep + 1) do
    let v := k * yStep
    out := out.push <| svg "line" #[("x1", L), ("x2", (L + pw : ℕ)), ("y1", y v), ("y2", y v),
      ("style", json% {stroke: $(ruleInk), strokeWidth: 1})]
    out := out.push <| svg "text" #[("x", (L - 6 : ℕ)), ("y", (y v + 3 : ℕ)), ("textAnchor", "end"),
      ("style", muted)] #[.text (toString v)]
  -- x labels
  let xStep := niceAbove ((n + 9) / 10)
  for k in List.range (n / xStep + 1) do
    let i := k * xStep
    out := out.push <| svg "text" #[("x", x i), ("y", (T + ph + 14 : ℕ)), ("textAnchor", "middle"),
      ("style", muted)] #[.text (toString i)]
  out := out.push <| svg "text" #[("x", (L + pw : ℕ)), ("y", (T + ph + 24 : ℕ)), ("textAnchor", "end"),
    ("style", muted)] #[.text "step"]
  -- lines and points
  for s in series do
    let pts := s.values.mapIdx fun i v => s!"{x i},{y v}"
    out := out.push <| svg "polyline" #[("points", " ".intercalate pts.toList),
      ("style", json% {fill: "none", stroke: $(s.ink), strokeWidth: 2,
        strokeLinejoin: "round", strokeLinecap: "round"})]
    if n ≤ 40 then
      for (v, i) in s.values.zipIdx do
        out := out.push <| svg "circle" #[("cx", x i), ("cy", y v), ("r", "2.5"),
          ("style", json% {fill: $(s.ink)})]
  -- direct labels at the line ends, moved apart so they do not overlap
  let ends := spreadOut 12 (series.map fun s => y (s.values.back?.getD 0))
  for (s, ly) in series.zip ends do
    out := out.push <| svg "text" #[("x", (x n + 8 : ℕ)), ("y", (ly + 3 : ℕ)),
      ("style", json% {fill: "currentColor", fontSize: "11px"})]
      #[.text s!"{s.name} {s.values.back?.getD 0}"]
  -- hover bands: one per step, with a tooltip giving every series' value
  let half := pw / (2 * max n 1)
  for i in List.range (n + 1) do
    let lines := series.toList.map fun s => s!"{s.name}: {s.values[i]?.getD 0}"
    out := out.push <| svg "rect" #[("x", (x i - min half (x i) : ℕ)), ("y", T),
      ("width", (2 * half : ℕ)), ("height", ph),
      ("style", json% {fill: "transparent", pointerEvents: "all"})]
      #[svg "title" #[] #[.text ("\n".intercalate (tips[i]?.getD s!"step {i}" :: lines))]]
  let legend := el "div" (json% {display: "flex", gap: "16px", fontSize: "11px"}) <|
    series.map fun s => el "span" (json% {display: "inline-flex", alignItems: "center",
      gap: "6px"}) #[el "span" (json% {width: "14px", height: "3px", borderRadius: "2px",
        background: $(s.ink)}), .text s.name]
  return el "div" (json% {display: "flex", flexDirection: "column", gap: "4px"})
    #[legend, svg "svg" #[("viewBox", s!"0 0 {W} {H}"),
      ("style", json% {width: "100%", maxWidth: $(s!"{W}px"), overflow: "visible"})] out]

end Visualise

open Visualise

/-- How to draw the states of a data structure. -/
class Drawable (σ : Type*) where
  /-- A picture of `after`, with what changed since `before` marked. -/
  drawStep : (before after : σ) → Html

/-- A picture of a single state. -/
def Drawable.draw {σ : Type*} [Drawable σ] (s : σ) : Html := drawStep s s

/-- What an amortised analysis adds to a picture: a potential (or stored credit) on states, and
the amortised cost of each operation, which may depend on the size of the state. -/
structure Analysis (σ Op : Type*) where
  /-- Column heading for the potential. -/
  name : String := "Φ"
  φ : σ → ℕ
  amort : Op → ℕ → ℕ

namespace DataStructure

variable {σ Op : Type*} (D : DataStructure σ Op)

/-- One step of a run: the operation, the states before and after, and the cost. -/
structure Step (σ Op : Type*) where
  op : Op
  before : σ
  after : σ
  cost : ℕ

/-- The steps of running `ops` from `s`. -/
def steps : σ → List Op → List (Step σ Op)
  | _, [] => []
  | s, op :: ops => ⟨op, s, D.tr s op, D.cost op s⟩ :: steps (D.tr s op) ops

/-- Running totals: `0`, then the sum of the first `i` values for each `i`. -/
private def totals (xs : Array ℕ) : Array ℕ :=
  xs.foldl (fun acc x => acc.push (acc.back?.getD 0 + x)) #[0]

/-- Pictures of running `ops` from `D.start`: a chart of the total cost after each step, then a
table of the steps. With an analysis `A`, the table also has amortised costs and the potential,
and the chart also has the total amortised cost. -/
def visualise [Drawable σ] [ToString Op] (ops : List Op) (A : Option (Analysis σ Op) := none) :
    Html := Id.run do
  let st := (D.steps D.start ops).toArray
  let costs := st.map (·.cost)
  let amorts := st.map fun s => match A with
    | some A => A.amort s.op (D.size s.before)
    | none => 0
  let φ (s : σ) : ℕ := match A with
    | some A => A.φ s
    | none => 0
  let φs := #[φ D.start] ++ st.map (φ ·.after)
  let bad (i : ℕ) : Bool := match st[i]? with
    | some s => costs[i]! + φ s.after > amorts[i]! + φ s.before
    | none => false
  let nBad := ((List.range st.size).filter bad).length
  let pname := (A.map (·.name)).getD "Φ"
  let (maxCost, maxAmort, maxφ) := (costs.foldl max 0, amorts.foldl max 0, φs.foldl max 0)
  -- table
  let cellStyle := json% {padding: "3px 10px", borderTop: $(s!"1px solid {ruleInk}"),
    verticalAlign: "middle", textAlign: "left"}
  let td (h : Html) : Html := .element "td" #[("style", cellStyle)] #[h]
  let mutedText (s : String) : Html := el "span" (json% {color: $(mutedInk)}) #[.text s]
  let opText (s : String) : Html :=
    el "code" (json% {fontFamily: "var(--vscode-editor-font-family, monospace)"}) #[.text s]
  let header := #["#", "op", "state", "cost"] ++
    (if A.isSome then #["amortised", pname] else #[])
  let headRow := .element "tr" #[] <| header.map fun h =>
    .element "th" #[("style", json% {padding: "3px 10px", textAlign: "left", fontWeight: 600,
      color: $(mutedInk)})] #[.text h]
  let analysisCells (amort : Html) (φ : ℕ) : Array Html :=
    if A.isSome then #[td amort, td (bar fullInk φ maxφ)] else #[]
  let startRow := .element "tr" #[] <|
    #[td (mutedText "0"), td (mutedText "start"), td (Drawable.draw D.start), td (mutedText "")] ++
    analysisCells (mutedText "") φs[0]!
  let stepRows := st.mapIdx fun i s =>
    let amort := if bad i then
        el "div" (json% {display: "flex", alignItems: "center", gap: "4px"})
          #[bar amortInk amorts[i]! maxAmort,
            el "span" (json% {color: $(removedInk), fontWeight: 600}) #[.text "✗"]]
      else bar amortInk amorts[i]! maxAmort
    .element "tr" #[] <|
      #[td (mutedText (toString (i + 1))), td (opText (toString s.op)),
        td (Drawable.drawStep s.before s.after), td (bar costInk costs[i]! maxCost)] ++
      analysisCells amort φs[i + 1]!
  let totalRow := .element "tr" #[("style", json% {fontWeight: 600})] <|
    #[td (.text ""), td (.text "total"), td (.text ""),
      td (bar costInk (costs.foldl (· + ·) 0) 0)] ++
    (if A.isSome then #[td (bar amortInk (amorts.foldl (· + ·) 0) 0), td (.text "")] else #[])
  let table := .element "table" #[("style", json% {borderCollapse: "collapse",
    fontSize: "12px", fontVariantNumeric: "tabular-nums"})]
    #[.element "thead" #[] #[headRow],
      .element "tbody" #[] (#[startRow] ++ stepRows ++ #[totalRow])]
  -- chart
  let tips := #["start"] ++ st.mapIdx fun i s => s!"step {i + 1}: {s.op}"
  let series := #[{ name := "cost", ink := costInk, values := totals costs : Series }] ++
    (if A.isSome then #[{ name := "amortised", ink := amortInk, values := totals amorts }]
      else #[])
  let heading (s : String) : Html := el "div" (json% {fontWeight: 600}) #[.text s]
  let check : Array Html := if A.isNone then #[] else
    if nBad = 0 then
      #[mutedText s!"✓ Every step has cost + {pname}(after) ≤ amortised + {pname}(before)."]
    else
      #[el "span" (json% {color: $(removedInk)})
        #[.text s!"✗ {nBad} of {st.size} steps have cost + {pname}(after) > amortised + \
          {pname}(before)."]]
  let chart := if st.isEmpty then #[] else
    #[heading "Total cost after each step", lineChart tips series]
  return el "div" (json% {display: "flex", flexDirection: "column", gap: "10px",
    padding: "4px 0"}) <| chart ++ #[heading "Steps"] ++ check ++ #[table]

end DataStructure

/-- `D.visualise ops` with the potential and amortised costs of `P`. -/
def PotentialMethod.visualise {σ Op : Type*} {D : DataStructure σ Op} [Drawable σ] [ToString Op]
    (P : PotentialMethod D) (ops : List Op) : Html :=
  D.visualise ops (some { φ := P.φ, amort := P.amort })

/-- `D.visualise ops` with the stored credit and amortised costs of `B`. -/
def BankerMethod.visualise {σ Op : Type*} {D : DataStructure σ Op} [Drawable σ] [ToString Op]
    (B : BankerMethod D) (ops : List Op) : Html :=
  D.visualise ops (some { name := "credit", φ := B.credit, amort := B.amort })
