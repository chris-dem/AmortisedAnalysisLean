/-!
# Amortised cost of a doubling dynamic array

We model a dynamic array that starts with capacity `c + 1` and doubles its
capacity whenever an append finds it full. Costs:

* a normal append costs `1`;
* a resizing append costs `3 * capacity + 1` (allocate + copy the old contents,
  then write the new element).

Main results, for `build n c` = the array after `n` appends starting from
`emptyArray c`:

* `build_capacity`  : the capacity is `2 ^ ⌈log₂ ⌈n / (c+1)⌉⌉ * (c + 1)`.
* `build_cost`      : the exact total cost.
* `amortised_linear_sharp` / `amortised_linear` : the cost is at most `7 * n`.
-/

/-! ## The model -/

structure ArrayTime where
  capacity : Nat
  size : Nat
  cost : Nat
  isValid : size ≤ capacity ∧ capacity > 0

/-- An empty array with initial capacity `n + 1` (so the capacity is never `0`). -/
def emptyArray (n : Nat) : ArrayTime := ⟨n + 1, 0, 0, by omega⟩

/-- Append one element, doubling the capacity first if the array is full. -/
def appendEl (arr : ArrayTime) : ArrayTime :=
  have := arr.isValid
  if h : arr.size ≥ arr.capacity then
    { capacity := 2 * arr.capacity
      size     := arr.size + 1
      cost     := arr.cost + 3 * arr.capacity + 1
      isValid  := by omega }
  else
    { capacity := arr.capacity
      size     := arr.size + 1
      cost     := arr.cost + 1
      isValid  := by omega }

/-- The array obtained by appending `n` elements to `emptyArray c`. -/
def build (n c : Nat) : ArrayTime := Nat.repeat appendEl n (emptyArray c)

/-! ## How a single append changes the array -/

section appendEl
variable (arr : ArrayTime)

theorem appendEl_size : (appendEl arr).size = arr.size + 1 := by
  unfold appendEl; split <;> rfl

theorem appendEl_capacity_of_full (h : arr.size ≥ arr.capacity) :
    (appendEl arr).capacity = 2 * arr.capacity := by
  simp [appendEl, h]

theorem appendEl_cost_of_full (h : arr.size ≥ arr.capacity) :
    (appendEl arr).cost = arr.cost + 3 * arr.capacity + 1 := by
  simp [appendEl, h]

theorem appendEl_capacity_of_not_full (h : ¬ arr.size ≥ arr.capacity) :
    (appendEl arr).capacity = arr.capacity := by
  simp [appendEl, h]

theorem appendEl_cost_of_not_full (h : ¬ arr.size ≥ arr.capacity) :
    (appendEl arr).cost = arr.cost + 1 := by
  simp [appendEl, h]

end appendEl

/-! ## Basic facts about `build` -/

section build
variable (n c : Nat)

/-! No `build` implies empty array -/
theorem build_zero : build 0 c = emptyArray c := rfl

/-! No `build` n+1 implies appending the array by 1 -/
theorem build_succ : build (n + 1) c = appendEl (build n c) := rfl

@[simp] theorem build_size : (build n c).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build_succ, appendEl_size, ih]

/-- `n` elements always fit in the array. -/
theorem build_size_le_capacity : n ≤ (build n c).capacity := by
  have := (build n c).isValid.1
  simpa using this

/-- The capacity never drops below the initial capacity. -/
theorem build_capacity_ge : c + 1 ≤ (build n c).capacity := by
  induction n with
  | zero => simp [build_zero, emptyArray]
  | succ n ih =>
    rw [build_succ]
    by_cases h : (build n c).size ≥ (build n c).capacity
    · rw [appendEl_capacity_of_full _ h]; omega
    · rw [appendEl_capacity_of_not_full _ h]; omega

end build

/-! ## The capacity

After `n` appends the capacity is `2 ^ k * (c + 1)`, where `k` is the
*least* exponent for which `n ≤ 2 ^ k * (c + 1)`.
-/

/-- `⌈log₂ n⌉` (with `ceilLog2 0 = 0`). -/
def ceilLog2 : Nat → Nat
  | 0     => 0
  | 1     => 0
  | n + 2 => (n + 1).log2 + 1

#eval ceilLog2 0  -- 0
#eval ceilLog2 2  -- 1
#eval ceilLog2 5  -- 3
#eval ceilLog2 8  -- 3

theorem ceilLog2_le_iff (n k : Nat) : ceilLog2 n ≤ k ↔ n ≤ 2 ^ k := by
  match n with
  | 0     => simp [ceilLog2]
  | 1     => simpa [ceilLog2] using Nat.one_le_two_pow
  | n + 2 =>
    have := Nat.log2_lt (n := n + 1) (k := k) (by omega)
    simp only [ceilLog2]
    omega

/-- The number of initial-capacity blocks needed to hold `n` elements:
`⌈n / (c + 1)⌉`. -/
def blocksNeeded (n c : Nat) : Nat := (n + c) / (c + 1)

/-- The capacity we expect after `n` appends. -/
def targetCapacity (n c : Nat) : Nat := 2 ^ ceilLog2 (blocksNeeded n c) * (c + 1)

/-- `ceilLog2 (blocksNeeded n c)` is the least `j` with `n ≤ 2 ^ j * (c + 1)`. -/
theorem ceilLog2_blocksNeeded_le_iff (n c j : Nat) :
    ceilLog2 (blocksNeeded n c) ≤ j ↔ n ≤ 2 ^ j * (c + 1) := by
  rw [blocksNeeded, ceilLog2_le_iff, Nat.div_le_iff_le_mul (by omega)]
  omega

/-- Multiplying by the same positive number preserves strict order of powers of 2. -/
theorem exp_lt_of_pow_mul_lt {k j m : Nat} (h : 2 ^ k * m < 2 ^ j * m) : k < j :=
  (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_mul_lt_mul_right h)

/-- The capacity is `2 ^ k * (c + 1)` for an exponent `k` that is minimal:
no smaller power of two times `c + 1` can hold `n` elements. -/
theorem build_capacity_exp (n c : Nat) :
    ∃ k, (build n c).capacity = 2 ^ k * (c + 1) ∧
      ∀ j, n ≤ 2 ^ j * (c + 1) → k ≤ j := by
  induction n with
  | zero => exact ⟨0, by simp [build_zero, emptyArray], fun j _ => Nat.zero_le j⟩
  | succ n ih =>
    obtain ⟨k, hcap, hmin⟩ := ih
    have hsize := build_size n c
    rw [build_succ]
    by_cases h : (build n c).size ≥ (build n c).capacity
    · -- Full: capacity doubles, so the exponent goes up by one.
      -- Minimality: the old capacity `2 ^ k * (c + 1)` equals `n`, so it is too small.
      refine ⟨k + 1, ?_, ?_⟩
      · rw [appendEl_capacity_of_full _ h, hcap, Nat.pow_succ]
        simp [Nat.mul_comm, Nat.mul_left_comm]
      · intro j hj
        have : 2 ^ k * (c + 1) < 2 ^ j * (c + 1) := by omega
        exact exp_lt_of_pow_mul_lt this
    · -- Not full: capacity and exponent are unchanged.
      refine ⟨k, ?_, ?_⟩
      · rw [appendEl_capacity_of_not_full _ h, hcap]
      · intro j hj
        exact hmin j (by omega)

/-- The capacity after `n` appends is exactly `targetCapacity n c`. -/
theorem build_capacity (n c : Nat) : (build n c).capacity = targetCapacity n c := by
  obtain ⟨k, hcap, hmin⟩ := build_capacity_exp n c
  have hfits : n ≤ 2 ^ k * (c + 1) := hcap ▸ build_size_le_capacity n c
  -- `k` and `ceilLog2 (blocksNeeded n c)` are both the least exponent that fits `n`.
  have hk : k = ceilLog2 (blocksNeeded n c) := by
    apply Nat.le_antisymm
    · exact hmin _ ((ceilLog2_blocksNeeded_le_iff n c _).mp (Nat.le_refl _))
    · exact (ceilLog2_blocksNeeded_le_iff n c k).mpr hfits
  rw [hcap, hk, targetCapacity]

/-! ## The cost -/

/-- The key invariant: every unit of capacity growth was paid for 3 times,
plus 1 per append. 
Cool re-arrangement and counting trick

basically you get the 2^k+1 -1 but you send the -1 to the ohter side to keep all positive
-/
theorem build_cost_add (n c : Nat) :
    (build n c).cost + 3 * (c + 1) = n + 3 * (build n c).capacity := by
  induction n with
  | zero => simp [build_zero, emptyArray]
  | succ n ih =>
    rw [build_succ]
    by_cases h : (build n c).size ≥ (build n c).capacity
    · rw [appendEl_cost_of_full _ h, appendEl_capacity_of_full _ h]; omega
    · rw [appendEl_cost_of_not_full _ h, appendEl_capacity_of_not_full _ h]; omega

/-- 
Either the array never resized, or its capacity is less than `2 * n - 2`
(right after a resize the capacity is `2 * (n - 1)`). 
* If its at exact capacity then 
  * n + 2 ≤ 2*n -> 2 ≤ n and we know that c + 1 < n  => 2 ≤ n
* If its at exact resizing then we have that
  * capacity = 2 * (n-1) => capacity + 2 = 2 *n
* If its not exact capacity and not resizing
  * Only case is if c + 2 > 2 * n but that would be impossible due to the fact
  * that capacity / 2 ≤ n ≤ cap
-/
theorem build_capacity_small (n c : Nat) :
    (build n c).capacity = c + 1 ∨
      (c + 1 < n ∧ (build n c).capacity + 2 ≤ 2 * n) := by
  induction n with
  | zero => simp [build_zero, emptyArray]
  | succ n ih =>
    have hsize := build_size n c
    have hfit := build_size_le_capacity n c
    rw [build_succ]
    by_cases h : (build n c).size ≥ (build n c).capacity
    · -- Full: the old capacity was exactly `n`, the new one is `2 * n`.
      rw [appendEl_capacity_of_full _ h]; omega
    · rw [appendEl_capacity_of_not_full _ h]; omega

/-! ## Amortised bounds -/

theorem build_cost (n c : Nat) :
    (build n c).cost = n + 3 * (targetCapacity n c - (c + 1)) := by
  have hcost := build_cost_add n c
  have hge := build_capacity_ge n c
  rw [build_capacity] at hcost hge
  omega



/-- The bound is attained at `n = 2 ^ k * (c + 1) + 1`, immediately after a resize. -/
theorem amortised_linear_sharp (n c : Nat) :
    (build n c).cost ≤ if n ≤ c + 1 then n else 7 * n - 3 * (c + 1) - 6 := by
  have h1:= build_cost n c
  rw [← build_capacity  _ _] at h1
  have h2 := build_capacity_small n c
  split <;> omega




theorem amortised_linear (n c : Nat) : (build n c).cost ≤ 7 * n := by
  have := build_cost_add n c
  have := build_capacity_small n c
  omega

-- Maybe attempt with other methods like the coin method

