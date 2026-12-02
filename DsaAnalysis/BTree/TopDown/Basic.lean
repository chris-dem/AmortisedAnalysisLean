import DsaAnalysis.BTree.Basic

open Cslib.Algorithms.Lean (TimeM)

/-! # Top-down B-trees

The CLRS B-tree. Insertion and deletion restructure on the way down, so they make a single pass
from the root to a leaf.

* `push x`: before moving down into a full child (`2κ - 1` keys), split it into two nodes with
  `κ - 1` keys each and move its middle key up into the current node. The current node is never
  full, so it has room. A full root is split first, under a new root.
* `delete x`: before moving down into a child with only `κ - 1` keys, give it another key. It
  takes one from a sibling with `κ` or more (a rotation), or else merges with a sibling and the
  key between them. The current node has a key to spare, so it can lose that key. If `x` is in an
  internal node, it is replaced by its predecessor or successor, from whichever neighbouring
  child has a key to spare, and that key is deleted from the child. If neither child has a key
  to spare, the two children merge around `x` and the deletion continues in the merged child.

Unlike the bottom-up scheme, a split leaves two nodes with the minimum number of keys
(`κ - 1`), and a merge leaves a node with the maximum (`2κ - 1`).

The recursion moves into freshly split or merged nodes, which are not subterms of the input. So
`ins` and `del` recurse on `fuel`, the number of levels left to visit. The top-level operations
supply enough fuel for every level.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*
  (3rd ed.), Chapter 18, *B-Trees*: §18.2 `B-TREE-INSERT`, §18.3 deletion.
-/

namespace BTree.TopDown

variable {α : Type*} [LinearOrder α]

/-- Insert `x` into a subtree whose root is not full, visiting at most `fuel` levels. -/
def ins (κ : ℕ) (w : CostModel) (x : α) : ℕ → BTree α → TimeM ℕ (BTree α)
  | 0, t => pure t
  | fuel + 1, node ks cs => do
    TimeM.tick w.visit
    let i := pos x ks
    if ks[i]? = some x then pure (node ks cs)
    else if cs.isEmpty then pure (node (ks.insertIdx i x) [])
    else match cs[i]? with
      | none => pure (node ks cs)
      | some c =>
        if 2 * κ ≤ c.keys.length + 1 then
          -- Child `i` is full: split it, then go down into the half that `x` belongs in.
          match splitAt (κ - 1) c.keys c.children with
          | some (l, m, r) => do
            TimeM.tick w.rebal
            let ks' := ks.insertIdx i m
            if x < m then do
              let l' ← ins κ w x fuel l
              pure (node ks' ((cs.set i l').insertIdx (i + 1) r))
            else if m < x then do
              let r' ← ins κ w x fuel r
              pure (node ks' ((cs.set i l).insertIdx (i + 1) r'))
            else pure (node ks' ((cs.set i l).insertIdx (i + 1) r))
          | none => pure (node ks cs)
        else do
          let c' ← ins κ w x fuel c
          pure (node ks (cs.set i c'))

/-- Delete `x` from a subtree whose root has a key to spare (or is the root of the whole tree),
visiting at most `fuel` levels. -/
def del (κ : ℕ) (w : CostModel) : ℕ → α → BTree α → TimeM ℕ (BTree α)
  | 0, _, t => pure t
  | fuel + 1, x, node ks cs => do
    TimeM.tick w.visit
    let i := pos x ks
    if cs.isEmpty then pure (node (ks.erase x) [])
    else if ks[i]? = some x then
      -- `x` is between children `i` and `i + 1`.
      match cs[i]?, cs[i + 1]? with
      | some y, some z =>
        if κ ≤ y.keys.length then
          -- Replace `x` by its predecessor, and delete that from child `i`.
          match y.maxKey with
          | some p => do
            let y' ← del κ w fuel p y
            pure (node (ks.set i p) (cs.set i y'))
          | none => pure (node ks cs)
        else if κ ≤ z.keys.length then
          -- Replace `x` by its successor, and delete that from child `i + 1`.
          match z.minKey with
          | some s => do
            let z' ← del κ w fuel s z
            pure (node (ks.set i s) (cs.set (i + 1) z'))
          | none => pure (node ks cs)
        else do
          -- Both children have `κ - 1` keys: merge them around `x`, and delete `x` from the
          -- merged child.
          TimeM.tick w.rebal
          let (ks', cs') := mergeAt ks cs i
          match cs'[i]? with
          | some yz => do
            let yz' ← del κ w fuel x yz
            pure (node ks' (cs'.set i yz'))
          | none => pure (node ks' cs')
      | _, _ => pure (node ks cs)
    else
      match cs[i]? with
      | none => pure (node ks cs)
      | some c =>
        if κ ≤ c.keys.length then do
          let c' ← del κ w fuel x c
          pure (node ks (cs.set i c'))
        else do
          -- Child `i` has only `κ - 1` keys: give it another before going down into it.
          TimeM.tick w.rebal
          let ((ks', cs'), j) := refill κ ks cs i
          match cs'[j]? with
          | some c' => do
            let c'' ← del κ w fuel x c'
            pure (node ks' (cs'.set j c''))
          | none => pure (node ks' cs')

/-- Insert `x`. A full root is split first, under a new root. -/
def push (κ : ℕ) (w : CostModel) (x : α) (t : BTree α) : TimeM ℕ (BTree α) :=
  if 2 * κ ≤ t.keys.length + 1 then
    match splitAt (κ - 1) t.keys t.children with
    | some (l, m, r) => do
      TimeM.tick w.rebal
      ins κ w x (t.height + 2) (node [m] [l, r])
    | none => ins κ w x (t.height + 1) t
  else ins κ w x (t.height + 1) t

/-- Delete `x`. If the root runs out of keys, its only child becomes the root. -/
def delete (κ : ℕ) (w : CostModel) (x : α) (t : BTree α) : TimeM ℕ (BTree α) :=
  shrink <$> del κ w (t.height + 1) x t

/-- One operation: the new tree, with the cost of computing it. -/
def step (κ : ℕ) (w : CostModel) : BTreeOps α → BTree α → TimeM ℕ (BTree α)
  | .push x, t => push κ w x t
  | .find x, t => ⟨t, (findM w x t).time⟩
  | .delete x, t => delete κ w x t

end BTree.TopDown

/-- Top-down B-trees of minimum degree `κ` with keys in `α`, as a `DataStructure`, with costs
given by `w`. -/
def TopDownBTree (α : Type*) [LinearOrder α] (κ : ℕ) (w : CostModel) :
    DataStructure (BTree α) (BTreeOps α) where
  start := .empty
  size := BTree.size
  tr t op := (BTree.TopDown.step κ w op t).ret
  cost op t := (BTree.TopDown.step κ w op t).time
