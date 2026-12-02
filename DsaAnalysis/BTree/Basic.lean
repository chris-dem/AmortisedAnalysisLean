import Cslib.Algorithms.Lean.TimeM
import DsaAnalysis.Basic

open Cslib.Algorithms.Lean (TimeM)

/-! # B-trees: shared definitions

The node type, the operations, the cost model, and the helpers used by both rebalancing schemes.
The schemes are in `BTree/BottomUp` and `BTree/TopDown`.

A B-tree stores a set of keys from a linear order `α`. Its parameter `κ` is the minimum degree
(CLRS's `t`): every node except the root holds between `κ - 1` and `2κ - 1` keys, and an internal
node with `k` keys has `k + 1` children (`WF`). The definitions work for any `κ`; the amortised
analysis needs `2 ≤ κ`.

## Cost model

An operation is charged `w.visit` for each node it visits and `w.rebal` for each split, merge or
rotation (moving a key through the parent from a sibling). Each scheme computes the new tree and
the cost together in `TimeM`, and its `DataStructure` takes `tr` and `cost` from the two parts.

* `w = ⟨0, 1⟩` counts only restructuring.
* `w = ⟨1, 1⟩` also counts the search path.

When an internal key is deleted, looking up its predecessor (or successor) is not charged: the
deletion that follows visits the same nodes.
-/

/-- Operations on a B-tree that stores a set of keys. -/
inductive BTreeOps (α : Type*) where
  /-- Insert `x`. Nothing changes if `x` is already present. -/
  | push (x : α)
  /-- Look `x` up. The tree does not change. -/
  | find (x : α)
  /-- Remove `x`. Nothing changes if `x` is absent. -/
  | delete (x : α)

/-- A B-tree node: its keys, in increasing order, and its children. A leaf has no children. An
internal node has one more child than keys, and the keys of child `i` lie between keys `i - 1`
and `i`. -/
inductive BTree (α : Type*) where
  | node (keys : List α) (children : List (BTree α))

/-- What each step of a B-tree operation costs. -/
structure CostModel where
  /-- Charged for each node an operation visits. -/
  visit : ℕ
  /-- Charged for each split, merge or rotation. -/
  rebal : ℕ

namespace BTree

variable {α : Type*}

/-- The empty B-tree: a leaf with no keys. -/
def empty : BTree α := node [] []

def keys : BTree α → List α
  | node ks _ => ks

def children : BTree α → List (BTree α)
  | node _ cs => cs

/-- The number of keys in the tree. -/
def size : BTree α → ℕ
  | node ks cs => ks.length + (cs.map size).sum

/-- The depth of the leftmost leaf. In a well-formed tree, every leaf is at this depth. -/
def height : BTree α → ℕ
  | node _ [] => 0
  | node _ (c :: _) => c.height + 1

/-- The smallest key: the first key of the leftmost leaf. -/
def minKey : BTree α → Option α
  | node ks [] => ks.head?
  | node _ (c :: _) => c.minKey

/-- The largest key: the last key of the rightmost leaf. -/
def maxKey : BTree α → Option α
  | node ks cs =>
    match _h : cs.getLast? with
    | none => ks.getLast?
    | some c => c.maxKey
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getLast? _h)
  simp only [node.sizeOf_spec]
  omega

/-- If the root has no keys and one child, make the child the root. Deletion uses this when the
root's last key has been merged into its child. -/
def shrink : BTree α → BTree α
  | node [] [c] => c
  | t => t

/-! ### Well-formed B-trees -/

/-- Every node of `t` holds between `κ - 1` and `2κ - 1` keys, every internal node has one more
child than keys, and every leaf is at depth `h`. -/
def Balanced (κ : ℕ) : ℕ → BTree α → Prop
  | 0, node ks cs => cs = [] ∧ κ ≤ ks.length + 1 ∧ ks.length + 1 ≤ 2 * κ
  | h + 1, node ks cs => cs.length = ks.length + 1 ∧ κ ≤ ks.length + 1 ∧
      ks.length + 1 ≤ 2 * κ ∧ ∀ c ∈ cs, Balanced κ h c

/-- A B-tree of minimum degree `κ`. Only the shape is constrained, not the order of the keys. The
root is exempt from the lower bound: a leaf root may have no keys, and an internal root needs
one. -/
def WF (κ : ℕ) : BTree α → Prop
  | node ks [] => ks.length + 1 ≤ 2 * κ
  | node ks cs => ∃ h, 1 ≤ ks.length ∧ ks.length + 1 ≤ 2 * κ ∧ cs.length = ks.length + 1 ∧
      ∀ c ∈ cs, Balanced κ h c

/-! ### Restructuring one node

These act on the keys `ks` and children `cs` of a node. Each returns its input unchanged if the
keys or children it needs are missing, which cannot happen in a well-formed tree. -/

/-- Split around key `m`: the first `m` keys and `m + 1` children go into the left node, key `m`
moves up, and the rest go into the right node. -/
def splitAt (m : ℕ) (ks : List α) (cs : List (BTree α)) : Option (BTree α × α × BTree α) :=
  match ks.drop m with
  | [] => none
  | k :: rks => some (node (ks.take m) (cs.take (m + 1)), k, node rks (cs.drop (m + 1)))

/-- Merge children `j` and `j + 1`, moving the key `ks[j]` between them down into the merged
child. -/
def mergeAt (ks : List α) (cs : List (BTree α)) (j : ℕ) : List α × List (BTree α) :=
  match ks[j]?, cs[j]?, cs[j + 1]? with
  | some k, some (node lks lcs), some (node rks rcs) =>
    (ks.eraseIdx j, (cs.eraseIdx (j + 1)).set j (node (lks ++ k :: rks) (lcs ++ rcs)))
  | _, _, _ => (ks, cs)

/-- Move a key from child `j` to child `j + 1`: the last key of child `j` replaces `ks[j]`, which
moves to the front of child `j + 1`, and the last child of child `j` moves with it. -/
def rotateRight (ks : List α) (cs : List (BTree α)) (j : ℕ) : List α × List (BTree α) :=
  match ks[j]?, cs[j]?, cs[j + 1]? with
  | some k, some (node lks lcs), some (node rks rcs) =>
    match lks.getLast? with
    | some k' =>
      (ks.set j k', (cs.set j (node lks.dropLast lcs.dropLast)).set (j + 1)
        (node (k :: rks) (lcs.getLast?.toList ++ rcs)))
    | none => (ks, cs)
  | _, _, _ => (ks, cs)

/-- Move a key from child `j + 1` to child `j`: the first key of child `j + 1` replaces `ks[j]`,
which moves to the end of child `j`, and the first child of child `j + 1` moves with it. -/
def rotateLeft (ks : List α) (cs : List (BTree α)) (j : ℕ) : List α × List (BTree α) :=
  match ks[j]?, cs[j]?, cs[j + 1]? with
  | some k, some (node lks lcs), some (node (k' :: rks) rcs) =>
    (ks.set j k', (cs.set j (node (lks ++ [k]) (lcs ++ rcs.head?.toList))).set (j + 1)
      (node rks rcs.tail))
  | _, _, _ => (ks, cs)

/-- Give child `i` one more key: rotate one in from a sibling that has a key to spare (`κ` or
more keys), and otherwise merge child `i` with a sibling. The left sibling is tried first.
Returns the node's new keys and children, and the index of the child that now holds child `i`'s
keys. -/
def refill (κ : ℕ) (ks : List α) (cs : List (BTree α)) (i : ℕ) :
    (List α × List (BTree α)) × ℕ :=
  let spare (j : ℕ) : Bool := match cs[j]? with
    | some c => κ ≤ c.keys.length
    | none => false
  if 0 < i ∧ spare (i - 1) then (rotateRight ks cs (i - 1), i)
  else if spare (i + 1) then (rotateLeft ks cs i, i)
  else if 0 < i then (mergeAt ks cs (i - 1), i - 1)
  else (mergeAt ks cs i, i)

/-! ### Search -/

variable [LinearOrder α]

/-- The index of the first key in `ks` that is at least `x`. In a node, `x` is either this key or
in the child with this index. -/
def pos (x : α) (ks : List α) : ℕ := ks.findIdx (fun k => x ≤ k)

/-- Look `x` up, charging `w.visit` for each node on the search path. -/
def findM (w : CostModel) (x : α) : BTree α → TimeM ℕ Bool
  | node ks cs => do
    TimeM.tick w.visit
    let i := pos x ks
    if ks[i]? = some x then pure true
    else match _h : cs[i]? with
      | none => pure false
      | some c => findM w x c
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? _h)
  simp only [node.sizeOf_spec]
  omega

end BTree
