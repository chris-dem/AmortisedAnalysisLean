import DsaAnalysis.BTree.Basic

open Cslib.Algorithms.Lean (TimeM)

/-! # Bottom-up B-trees

Insertion and deletion first go down to a leaf. On the way back up, they restructure only the
nodes that overflowed or underflowed.

* `push x` inserts `x` into its leaf. A node that now has `2κ` keys splits into nodes with
  `κ - 1` and `κ` keys, and its middle key moves up into the parent, which may overflow in turn.
  If the root splits, a new root is made above it.
* `delete x` removes `x` from its leaf. If `x` is in an internal node, it is replaced by its
  predecessor (the largest key of the child to its left), which is removed from its leaf
  instead. A node that now has `κ - 2` keys takes a key from a sibling that has `κ` or more
  (a rotation). Otherwise it merges with a sibling and the key between them, so the parent loses
  a key and may underflow in turn. If the root runs out of keys, its only child becomes the
  root.

A split leaves nodes with `κ - 1` and `κ` keys, and a merge leaves a node with `2κ - 2` keys, one
short of the maximum. Every internal node other than the root has between `κ` and `2κ` children,
so these are Huddleston and Mehlhorn's `(a, b)`-trees with `b = 2a`. They show that for these the
number of splits, merges and rotations is amortised `O(1)` per operation.

## References

* S. Huddleston and K. Mehlhorn, *A new data structure for representing sorted lists*,
  Acta Informatica 17 (1982), 157–184.
-/

namespace BTree.BottomUp

variable {α : Type*}

/-- The result of inserting into a subtree. -/
inductive Ins (α : Type*) where
  /-- The subtree did not overflow. -/
  | ok (t : BTree α)
  /-- The subtree overflowed and split into `l` and `r`. The key `m` moves up into the parent. -/
  | split (l : BTree α) (m : α) (r : BTree α)

/-- The node with keys `ks` and children `cs`, split in two if it has overflowed (`2κ` keys). -/
def mkNode (κ : ℕ) (w : CostModel) (ks : List α) (cs : List (BTree α)) : TimeM ℕ (Ins α) :=
  if ks.length < 2 * κ then pure (.ok (node ks cs))
  else match splitAt (κ - 1) ks cs with
    | some (l, m, r) => do
      TimeM.tick w.rebal
      pure (.split l m r)
    | none => pure (.ok (node ks cs))

/-- Repair child `i` after a deletion below it. If the child has underflowed (fewer than `κ - 1`
keys), it takes a key from a sibling or merges with one. -/
def fix (κ : ℕ) (w : CostModel) (ks : List α) (cs : List (BTree α)) (i : ℕ) :
    TimeM ℕ (BTree α) :=
  match cs[i]? with
  | some c =>
    if c.keys.length + 1 < κ then do
      TimeM.tick w.rebal
      let ((ks', cs'), _) := refill κ ks cs i
      pure (node ks' cs')
    else pure (node ks cs)
  | none => pure (node ks cs)

variable [LinearOrder α]

/-- Insert `x` into a subtree. -/
def ins (κ : ℕ) (w : CostModel) (x : α) : BTree α → TimeM ℕ (Ins α)
  | node ks cs => do
    TimeM.tick w.visit
    let i := pos x ks
    if ks[i]? = some x then pure (.ok (node ks cs))
    else if cs.isEmpty then mkNode κ w (ks.insertIdx i x) []
    else match _h : cs[i]? with
      | none => pure (.ok (node ks cs))
      | some c => do
        match ← ins κ w x c with
        | .ok c' => pure (.ok (node ks (cs.set i c')))
        | .split l m r => mkNode κ w (ks.insertIdx i m) ((cs.set i l).insertIdx (i + 1) r)
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? _h)
  simp only [node.sizeOf_spec]
  omega

/-- Delete `x` from a subtree. The root of the result may have underflowed; the caller repairs
it with `fix`. -/
def del (κ : ℕ) (w : CostModel) (x : α) : BTree α → TimeM ℕ (BTree α)
  | node ks cs => do
    TimeM.tick w.visit
    let i := pos x ks
    if cs.isEmpty then pure (node (ks.erase x) [])
    else match _h : cs[i]? with
      | none => pure (node ks cs)
      | some c =>
        if ks[i]? = some x then
          -- `x` is between children `i` and `i + 1`: replace it by its predecessor, the largest
          -- key of child `i`, and delete that from child `i` instead.
          match c.maxKey with
          | some p => do
            let c' ← del κ w p c
            fix κ w (ks.set i p) (cs.set i c') i
          | none => pure (node ks cs)
        else do
          let c' ← del κ w x c
          fix κ w ks (cs.set i c') i
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem (List.mem_of_getElem? _h)
    simp only [node.sizeOf_spec]
    omega

/-- Insert `x`. If the root splits, a new root is made above the two halves. -/
def push (κ : ℕ) (w : CostModel) (x : α) (t : BTree α) : TimeM ℕ (BTree α) := do
  match ← ins κ w x t with
  | .ok t' => pure t'
  | .split l m r => pure (node [m] [l, r])

/-- Delete `x`. If the root runs out of keys, its only child becomes the root. -/
def delete (κ : ℕ) (w : CostModel) (x : α) (t : BTree α) : TimeM ℕ (BTree α) :=
  shrink <$> del κ w x t

/-- One operation: the new tree, with the cost of computing it. -/
def step (κ : ℕ) (w : CostModel) : BTreeOps α → BTree α → TimeM ℕ (BTree α)
  | .push x, t => push κ w x t
  | .find x, t => ⟨t, (findM w x t).time⟩
  | .delete x, t => delete κ w x t

end BTree.BottomUp

/-- Bottom-up B-trees of minimum degree `κ` with keys in `α`, as a `DataStructure`, with costs
given by `w`. -/
def BottomUpBTree (α : Type*) [LinearOrder α] (κ : ℕ) (w : CostModel) :
    DataStructure (BTree α) (BTreeOps α) where
  start := .empty
  size := BTree.size
  tr t op := (BTree.BottomUp.step κ w op t).ret
  cost op t := (BTree.BottomUp.step κ w op t).time
