# Amortised Analysis of data structures in Lean

Amortised analysis of data structures in Lean 4, built on
[cslib](https://github.com/leanprover/cslib) and Mathlib.

A data structure is a cslib deterministic automaton (`Automata.DA`: a transition function `tr`
and a `start` state) with a cost for each operation. The analysis methods (potential, banker's,
…) are certificates that bound the total cost of any sequence of operations run from `start`.

## Status

Everything builds and has no `sorry`s.

| File | Contents |
| --- | --- |
| `DsaAnalysis/Basic.lean` | `DataStructure`, the `TimeM` view of runs (`stepM`, `runM`, `totalCost`), reachable states |
| `DsaAnalysis/AmortisedComplexity/Basic.lean` | `aggregateRun` and the `AmortisedAnalysisMethod` class |
| `DsaAnalysis/AmortisedComplexity/PotentialMethod.lean` | Potential method and its soundness theorem |
| `DsaAnalysis/AmortisedComplexity/BankerMethod.lean` | Banker's method, reduced to the potential method |
| `DsaAnalysis/AmortisedComplexity/AggregationMethod.lean` | Empty: aggregate method not started |
| `DsaAnalysis/DynamicArray/Basic.lean` | Doubling dynamic array as a `DataStructure` |
| `DsaAnalysis/DynamicArray/PotentialDynArray.lean` | Potential-method analysis of the dynamic array |
| `DsaAnalysis/DynamicArray/OldMethod.lean` | Standalone direct analysis of the dynamic array |
| `DsaAnalysis/DynamicArray/Visualise.lean` | Infoview pictures of dynamic-array runs |
| `DsaAnalysis/TwoStackQueue/Basic.lean` | Queue made of two stacks as a `DataStructure` |
| `DsaAnalysis/TwoStackQueue/TSQueueBanker.lean` | Banker's-method analysis of the two-stack queue |
| `DsaAnalysis/TwoStackQueue/Visualise.lean` | Infoview pictures of two-stack-queue runs |
| `DsaAnalysis/Visualise/Basic.lean` | `#html` pictures of runs: states, costs, potential, cost chart |
| `DsaAnalysis/Visualise/Goal.lean` | Infoview pictures of the states in a proof goal |

## Framework

**`DataStructure σ Op`** extends `Automata.DA σ Op` with:

- `cost : Op → σ → ℕ`, the cost of applying an operation in a state;
- `size : σ → ℕ`, a size measure that amortised costs may depend on.

The cost of running a list of operations is computed in cslib's `TimeM` monad by `runM` (from
`start`) and `runM'` (from any state). `totalCost ops` is the cost of `ops` run from `start`.
`runM'_ret` shows that the state a `TimeM` run ends in is the state cslib's `mtr` reaches, so
cslib's FLTS/LTS results apply to the state-only view. `ReachableState s` means that some list of
operations takes `start` to `s`.

**`aggregateRun D amort s ops acc`** adds up the amortised cost `amort op (size s)` at each state
along the run.

**`AmortisedAnalysisMethod T D`** is a class for a type of certificates `T`. Each certificate
gives a per-operation bound and a proof that

```
∃ c, ∀ ops, D.totalCost ops ≤ c * aggregateRun D bound D.start ops 0
```

### Potential method

`PotentialMethod D` is a potential `φ` with `φ start = 0`, plus amortised costs `amort` such
that every step from a reachable state satisfies

```
cost op s + φ (tr s op) ≤ amort op (size s) + φ s
```

`potenial_method_bound` proves `totalCost ops ≤ aggregateRun D amort start ops 0`.

### Banker's method

`BankerMethod D` stores credit in the state, starting at `0`. On each step, the stored credit
plus the operation's charge must cover the cost (`enough`), and what is stored afterwards is at
most what is left over (`stored`). `toPotentialMethod` turns it into a potential argument with
the credit as the potential, and `banker_method_bound` follows from that.

## Dynamic array

`DynArray c` (with `c ≠ 0` the initial capacity) supports three operations:

| Operation | Effect | Cost |
| --- | --- | --- |
| `add` when full | size + 1, capacity doubles | `3 * capacity + 1` |
| `add` otherwise | size + 1 | `1` |
| `delete` | size − 1 (truncated at 0) | `1` |
| `other` | none | `1` |

`potential_of_amortised c` uses the potential `φ = 3 * (2 * size − capacity)`. It certifies
amortised cost `7` for `add` and `1` for `delete` and `other`.

`OldMethod.lean` is an earlier standalone model with `add` only, where `build n c` is the array
after `n` appends to an empty array of capacity `c + 1`. It proves:

- `build_capacity`: the capacity is `2 ^ ⌈log₂ ⌈n / (c + 1)⌉⌉ * (c + 1)`;
- `build_cost`: the exact total cost, `n + 3 * (capacity − (c + 1))`;
- `amortised_linear`: the total cost is at most `7 * n`;
- `amortised_linear_sharp`: a sharper bound, attained just after a resize.

## Visualisation

`DsaAnalysis/Visualise/Basic.lean` draws runs in the infoview with ProofWidgets (already a
Mathlib dependency). Put the cursor on a `#html` command:

```lean
#html (DynArray 1).visualise (List.replicate 9 .add)
#html (potential_of_amortised 1).visualise [.add, .add, .delete, .add]
#html banker_of_amortised_two_stack.visualise [.push, .push, .pop, .pop]
```

Each step shows the operation, a picture of the new state with the change marked (added,
copied/moved, removed), and its cost. With a `PotentialMethod` or `BankerMethod`, it also shows
the amortised cost and the potential or credit, and a chart compares total cost with total
amortised cost. A step where `cost + Φ(after) ≤ amortised + Φ(before)` fails is marked ✗, so
`D.visualise ops (some { φ := …, amort := … })` can test a potential before it is proved.

To draw another structure, give its state type a `Drawable` instance and its operation type a
`ToString` instance.

### Inside proofs

`DsaAnalysis/Visualise/Goal.lean` draws the states that appear in a proof goal. A file that
imports a structure's `Visualise` module turns it on with

```lean
show_panel_widgets [local ProofWidgets.GoalTypePanel, local ProofWidgets.SelectionPanel]
```

(`PotentialDynArray.lean` and `TSQueueBanker.lean` already do). The infoview then draws the
main goal, and shift-clicking a subterm or hypothesis draws just that.

Each step in the goal, written `D.tr s op` or `D.cost op s`, gets one card per case: the case's
condition and the step's cost in that case, then the state before and after, with what was
added, moved or removed marked. While `op` is a variable there is a set of cards per operation,
and cases that a hypothesis rules out (as after `split_ifs`) are left out. Symbolic counts are
drawn as `■ ■ ⋯ ■` with the count underneath; counts that are numerals, closed terms, or fixed
by a hypothesis such as `(s.out_stack == 0) = true` are drawn as that many cells.

To draw another structure in proofs, register a presenter built with `statePresenter` and a
`GoalDrawing`, as `dynamicArrayPresenter` does.

## Building

Requires Lean `v4.36.0`. Mathlib and cslib are pinned to `v4.36.0` in `lakefile.toml`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## References

- CMU 15-451 (Spring 2025), *Lecture 7: Amortized Analysis*,
  <https://www.cs.cmu.edu/~15451-s25/notes/lecture07.pdf>
- J. Erickson, *Algorithms*, Lecture 14: Amortized Analysis (Illinois CS 473, Fall 2013),
  <https://courses.grainger.illinois.edu/cs473/fa2013/notes/14-amortize.pdf>
- Wikipedia, *Potential method*, <https://en.wikipedia.org/wiki/Potential_method>
