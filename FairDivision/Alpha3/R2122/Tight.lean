import FairDivision.Alpha3.R2122.Core

/-!
# Sharpness of the two-partition statement (Proposition 4 of the note)

The nine-cell example of Section 6 of the note.  Cells `0, …, 8` are the cells of the
3×3 grid in row-major order (cell `k` here is cell `k + 1` in the note); agent `0` (`r`) owns the rows,
agent `1` (`c`) the columns, and agent `2` (`t`) has no partition.  Integer values

    r = (4 4 14 / 10 6 6 / 10 11 1),  c = (4 5 15 / 9 6 6 / 9 11 1),
    t = (66/13) · (1 1 3 / 2 1 1 / 2 2 0),

all multiplied by `(q + 1) / 22`, so that rows (for `r`) and columns (for `c`) are worth
`q + 1` and `t`'s total is `3q + 3`.

* `stuck_nat`: in every allocation of the nine cells, `r ≤ 21`, `c ≤ 21` or `t`'s weight
  is at most `4` (checked by the kernel over all `3^9` allocations, in nine parts).
* `tight_pair`: for every `q > 21`, the example satisfies all hypotheses of `Pair.gt21`
  (Theorem 3 of the note): the pair structure, the cut rule and the G condition.  Hence
  the constant `21` of `Pair.gt21` cannot be improved.
* `tight_stuck`: for every `q > 21`, every allocation leaves some agent below `q`.
* `tight_t_rej`: every partition of the cells has a bundle worth less than `q` to `t`
  (for `q > 12`), so `t`'s maximin share is below `q` and the example is not a
  counterexample to `stuck_gt21` (which assumes a partition worth `q + 1` for `t` too).
* `tight_at_21`: at `q = 21` the allocation of cells `({4,5,6}, {2,3,9}, {1,7,8})` (paper
  numbering) to `(r, c, t)` gives every agent at least `21`, so the example is stuck
  exactly for `q > 21`.

The statements and proofs were written with AI assistance; their review status is
stated in the section "Status and use of AI" of the note (`paper/mms3-21-22.tex`).
-/

namespace FairDivision.Alpha3.R2122.Tight
open scoped BigOperators
open Finset

/-- `r`'s values of the nine cells (row-major). -/
def rN : Fin 9 → ℕ := ![4, 4, 14, 10, 6, 6, 10, 11, 1]
/-- `c`'s values of the nine cells. -/
def cN : Fin 9 → ℕ := ![4, 5, 15, 9, 6, 6, 9, 11, 1]
/-- `t`'s weights; `t`'s value of a cell is `66/13` times its weight. -/
def wN : Fin 9 → ℕ := ![1, 1, 3, 2, 1, 1, 2, 2, 0]

/-- The rows (`r`'s partition) and the columns (`c`'s partition). -/
def rowP : Allocation (Fin 9) := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
def colP : Allocation (Fin 9) := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- The sum of `f` over bundle `k` of `a`. -/
def sN (f : Fin 9 → ℕ) (a : Fin 9 → Fin 3) (k : Fin 3) : ℕ :=
  ∑ g, if a g = k then f g else 0

/-- The allocation with the given owners of the nine cells. -/
def vec9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 3) : Fin 9 → Fin 3 :=
  ![a0, a1, a2, a3, a4, a5, a6, a7, a8]

theorem eq_vec9 (a : Fin 9 → Fin 3) :
    a = vec9 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) := by
  funext g; fin_cases g <;> rfl

/-- The same sum written out (for the kernel computation). -/
def s9 (f : Fin 9 → ℕ) (b : Fin 9 → Fin 3) (k : Fin 3) : ℕ :=
  (if b 0 = k then f 0 else 0) + ((if b 1 = k then f 1 else 0) + ((if b 2 = k then f 2 else 0) +
  ((if b 3 = k then f 3 else 0) + ((if b 4 = k then f 4 else 0) + ((if b 5 = k then f 5 else 0) +
  ((if b 6 = k then f 6 else 0) + ((if b 7 = k then f 7 else 0) + (if b 8 = k then f 8 else 0))))))))

theorem sN_eq (f : Fin 9 → ℕ) (b : Fin 9 → Fin 3) (k : Fin 3) : sN f b k = s9 f b k := by
  simp only [sN, s9, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-! The finite checks, split into nine kernel computations of `3^7` cases each. -/

theorem stuckC_00 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 0 0 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 0 0 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 0 0 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_01 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 0 1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 0 1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 0 1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_02 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 0 2 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 0 2 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 0 2 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_10 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 1 0 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 1 0 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 1 0 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_11 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 1 1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 1 1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 1 1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_12 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 1 2 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 1 2 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 1 2 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_20 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 2 0 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 2 0 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 2 0 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_21 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 2 1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 2 1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 2 1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem stuckC_22 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 rN (vec9 2 2 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
    s9 cN (vec9 2 2 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
    s9 wN (vec9 2 2 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_00 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 0 0 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 0 0 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 0 0 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_01 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 0 1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 0 1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 0 1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_02 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 0 2 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 0 2 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 0 2 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_10 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 1 0 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 1 0 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 1 0 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_11 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 1 1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 1 1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 1 1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_12 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 1 2 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 1 2 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 1 2 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_20 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 2 0 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 2 0 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 2 0 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_21 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 2 1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 2 1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 2 1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

theorem tC_22 : ∀ a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    s9 wN (vec9 2 2 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
    s9 wN (vec9 2 2 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
    s9 wN (vec9 2 2 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
  decide +kernel

/-- **The finite check.**  In every allocation of the nine cells, `r` gets at most `21`,
or `c` gets at most `21`, or `t` gets weight at most `4`. -/
theorem stuck_nat (a : Fin 9 → Fin 3) :
    sN rN a 0 ≤ 21 ∨ sN cN a 1 ≤ 21 ∨ sN wN a 2 ≤ 4 := by
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 3,
      s9 rN (vec9 a0 a1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 21 ∨
      s9 cN (vec9 a0 a1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 21 ∨
      s9 wN (vec9 a0 a1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
    intro a0 a1
    fin_cases a0 <;> fin_cases a1
    exacts [stuckC_00, stuckC_01, stuckC_02, stuckC_10, stuckC_11, stuckC_12,
      stuckC_20, stuckC_21, stuckC_22]
  rw [eq_vec9 a, sN_eq, sN_eq, sN_eq]; exact key _ _ _ _ _ _ _ _ _

/-- `t` has no partition of the cells into three bundles of weight at least `5` each. -/
theorem t_nat (a : Fin 9 → Fin 3) : ∃ m, sN wN a m ≤ 4 := by
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 3,
      s9 wN (vec9 a0 a1 a2 a3 a4 a5 a6 a7 a8) 0 ≤ 4 ∨
      s9 wN (vec9 a0 a1 a2 a3 a4 a5 a6 a7 a8) 1 ≤ 4 ∨
      s9 wN (vec9 a0 a1 a2 a3 a4 a5 a6 a7 a8) 2 ≤ 4 := by
    intro a0 a1
    fin_cases a0 <;> fin_cases a1
    exacts [tC_00, tC_01, tC_02, tC_10, tC_11, tC_12, tC_20, tC_21, tC_22]
  rw [eq_vec9 a]
  rcases key (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) with h | h | h
  · exact ⟨0, by rw [sN_eq]; exact h⟩
  · exact ⟨1, by rw [sN_eq]; exact h⟩
  · exact ⟨2, by rw [sN_eq]; exact h⟩

/-- The valuations of the example, scaled so that rows / columns are worth `q + 1`. -/
noncomputable def tv (q : ℝ) : Values (Fin 9) :=
  ![fun g => (q + 1) / 22 * (rN g : ℝ), fun g => (q + 1) / 22 * (cN g : ℝ),
    fun g => (q + 1) / 22 * (66 / 13) * (wN g : ℝ)]

theorem value_scaled (k : ℝ) (f : Fin 9 → ℕ) (a : Allocation (Fin 9)) (m : Fin 3) :
    value (fun g => k * (f g : ℝ)) (items a m) = k * (sN f a m : ℝ) := by
  unfold value items sN
  rw [Finset.sum_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

theorem tv0 (q : ℝ) (a : Allocation (Fin 9)) (m : Fin 3) :
    value (tv q 0) (items a m) = (q + 1) / 22 * (sN rN a m : ℝ) :=
  value_scaled _ rN a m

theorem tv1 (q : ℝ) (a : Allocation (Fin 9)) (m : Fin 3) :
    value (tv q 1) (items a m) = (q + 1) / 22 * (sN cN a m : ℝ) :=
  value_scaled _ cN a m

theorem tv2 (q : ℝ) (a : Allocation (Fin 9)) (m : Fin 3) :
    value (tv q 2) (items a m) = (q + 1) / 22 * (66 / 13) * (sN wN a m : ℝ) :=
  value_scaled _ wN a m

theorem tv_nonneg {q : ℝ} (hq : 0 < q) (i : Fin 3) (g : Fin 9) : 0 ≤ tv q i g := by
  have h : 0 ≤ (q + 1) / 22 := by positivity
  fin_cases i
  · change 0 ≤ (q + 1) / 22 * (rN g : ℝ)
    exact mul_nonneg h (Nat.cast_nonneg _)
  · change 0 ≤ (q + 1) / 22 * (cN g : ℝ)
    exact mul_nonneg h (Nat.cast_nonneg _)
  · change 0 ≤ (q + 1) / 22 * (66 / 13) * (wN g : ℝ)
    exact mul_nonneg (mul_nonneg h (by norm_num)) (Nat.cast_nonneg _)

/-- Below `22` for `r` or `c`, or weight below `5` for `t`, means rejection at `q > 21`. -/
theorem rej_of_21 {q : ℝ} (hq : 21 < q) {n : ℕ} (hn : n ≤ 21) :
    (q + 1) / 22 * (n : ℝ) < q := by
  have : (n : ℝ) ≤ 21 := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

theorem rej_of_4 {q : ℝ} (hq : 12 < q) {n : ℕ} (hn : n ≤ 4) :
    (q + 1) / 22 * (66 / 13) * (n : ℝ) < q := by
  have : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- **The example is stuck at every `q > 21`.** -/
theorem tight_stuck {q : ℝ} (hq : 21 < q) (a : Allocation (Fin 9)) :
    ∃ i, value (tv q i) (items a i) < q := by
  rcases stuck_nat a with h | h | h
  · exact ⟨0, by rw [tv0]; exact rej_of_21 hq h⟩
  · exact ⟨1, by rw [tv1]; exact rej_of_21 hq h⟩
  · exact ⟨2, by rw [tv2]; exact rej_of_4 (by linarith) h⟩

/-- `C₀ \ R₀` is the set of cells `d, g` (`3, 6`). -/
def dg : Allocation (Fin 9) := ![1, 1, 1, 0, 1, 1, 0, 1, 1]

theorem items_dg : items colP 0 \ items rowP 0 = items dg 0 := by decide

/-- **Proposition 4 (sharpness of Theorem 3).**  For every `q > 21`, the scaled nine-cell
example satisfies all hypotheses of `Pair.gt21` with `r = 0`, `c = 1`, `t = 2`, rows
`rowP` and columns `colP`. -/
theorem tight_pair {q : ℝ} (hq : 21 < q) :
    (∀ a g, 0 ≤ tv q a g) ∧ Pair (tv q) q 0 1 2 rowP colP ∧ CutRule (tv q) q ∧
      value (tv q 2) (items colP 0 \ items rowP 0) < q := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hq12 : (12 : ℝ) < q := by linarith
  refine ⟨tv_nonneg hq0, ?_, cutRule_of_stuck (tight_stuck hq), ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [tv0, show sN rN rowP i = 22 by fin_cases i <;> decide]; push_cast; ring
    · intro j
      rw [tv1, show sN cN colP j = 22 by fin_cases j <;> decide]; push_cast; ring
    · rw [value_total _ rowP, tv2, tv2, tv2,
        show sN wN rowP 0 = 5 by decide, show sN wN rowP 1 = 4 by decide,
        show sN wN rowP 2 = 4 by decide]
      push_cast; ring
    · intro i hi
      rw [tv1]; apply rej_of_21 hq
      fin_cases i
      · exact absurd rfl hi
      · decide
      · decide
    · intro i hi
      rw [tv2]; apply rej_of_4 hq12
      fin_cases i
      · exact absurd rfl hi
      · decide
      · decide
    · intro j hj
      rw [tv0]; apply rej_of_21 hq
      fin_cases j
      · exact absurd rfl hj
      · decide
      · decide
    · intro j hj
      rw [tv2]; apply rej_of_4 hq12
      fin_cases j
      · exact absurd rfl hj
      · decide
      · decide
  · rw [items_dg, tv2]; exact rej_of_4 hq12 (by decide)

/-- `t` has no partition worth `q` per bundle (for `q > 12`): every partition of the
cells has a bundle that `t` values below `q`.  Hence `t`'s maximin share is below `q`
(by `mms_attained`), and the example does not contradict `stuck_gt21`. -/
theorem tight_t_rej {q : ℝ} (hq : 12 < q) (p : Allocation (Fin 9)) :
    ∃ m, value (tv q 2) (items p m) < q :=
  (t_nat p).elim fun m hm => ⟨m, by rw [tv2]; exact rej_of_4 hq hm⟩

/-- At `q = 21` the example is not stuck: `r` gets cells `3, 4, 5`, `c` gets `1, 2, 8`, `t` gets
`0, 6, 7` (cells `{4,5,6}`, `{2,3,9}`, `{1,7,8}` of the note). -/
theorem tight_at_21 :
    ∃ a : Allocation (Fin 9), ∀ i, (21 : ℝ) ≤ value (tv 21 i) (items a i) := by
  refine ⟨![2, 1, 1, 0, 0, 0, 2, 2, 1], fun i => ?_⟩
  fin_cases i
  · change (21 : ℝ) ≤ value (tv 21 0) (items ![2, 1, 1, 0, 0, 0, 2, 2, 1] 0)
    rw [tv0, show sN rN ![2, 1, 1, 0, 0, 0, 2, 2, 1] 0 = 22 by decide]; norm_num
  · change (21 : ℝ) ≤ value (tv 21 1) (items ![2, 1, 1, 0, 0, 0, 2, 2, 1] 1)
    rw [tv1, show sN cN ![2, 1, 1, 0, 0, 0, 2, 2, 1] 1 = 21 by decide]; norm_num
  · change (21 : ℝ) ≤ value (tv 21 2) (items ![2, 1, 1, 0, 0, 0, 2, 2, 1] 2)
    rw [tv2, show sN wN ![2, 1, 1, 0, 0, 0, 2, 2, 1] 2 = 5 by decide]; norm_num

end FairDivision.Alpha3.R2122.Tight
