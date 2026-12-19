import FairDivision.Alpha3.R2122.Core

/-!
# 21/22-MMS for three agents, end to end

`mms_three_21_22`: three agents with nonnegative additive values on any finite set of
goods; some allocation gives every agent at least `21/22` of her maximin share
(`FairDivision.Alpha3.mms`, the unconstrained three-bundle MMS of `Alpha3/MMS.lean`).

The bound itself is not new: LoopGT (C. Zhao, arXiv:2612.20956) obtained 21/22 as its
first solution and 24/25 later, both checked in Lean with computer-found case trees.
This file checks the argument of `Core.lean` (Theorem 1 of the note).

Reduction (reusing `Alpha3/FNEnd.lean`): agents with MMS `0` are handled by cut and
choose on another agent's MMS partition (`cut_choose_exact`, `mms_le_ps`); otherwise each
agent's MMS partition is rescaled bundle by bundle to `22` (`bundleScale`), which loses at
most the factor `22 / MMS` on every set (`value_bundleScale_le`), and `stuck_gt21` with
`q = 21` gives the contradiction.

The statements and proofs were written with AI assistance; their review status is
stated in the section "Status and use of AI" of the note (`paper/mms3-21-22.tex`).
-/

namespace FairDivision.Alpha3.R2122
open scoped BigOperators
open Finset FairDivision.Alpha3.FNEnd

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- If agent `k` has MMS `0`, the other two agents `i`, `j` share by cut and choose. -/
theorem zero_case (v : Values G) (hv : ∀ i g, 0 ≤ v i g) (p : Fin 3 → Allocation G)
    (hp : ∀ i r, Alpha3.mms (v i) ≤ value (v i) (items (p i) r))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : Alpha3.mms (v k) = 0) :
    ∃ a : Allocation G, ∀ x, (21 / 22 : ℝ) * Alpha3.mms (v x) ≤ value (v x) (items a x) := by
  obtain ⟨a, ha1, ha2⟩ := cut_choose_exact (v i) (v j) (p i) _ (hp i) i j
  refine ⟨a, fun x => ?_⟩
  have hnn : ∀ y, 0 ≤ Alpha3.mms (v y) := fun y => mms_nonneg (hv y)
  have hval : ∀ y (S : Finset G), 0 ≤ value (v y) S :=
    fun y S => Finset.sum_nonneg (fun g _ => hv y g)
  rcases third_cases hij hik hjk x with rfl | rfl | rfl
  · have := hnn x; linarith
  · have := mms_le_ps (v x); have := hnn x; linarith
  · rw [hk, mul_zero]; exact hval x _

/-- **21/22-MMS for three agents.**  Three agents with nonnegative additive valuations on
any finite set of goods: some allocation gives every agent at least `21/22` of her
maximin share. -/
theorem mms_three_21_22 (v : Values G) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : Allocation G, ∀ i, (21 / 22 : ℝ) * Alpha3.mms (v i) ≤ value (v i) (items a i) := by
  have hpart : ∀ i, ∃ p : Allocation G, ∀ r, Alpha3.mms (v i) ≤ value (v i) (items p r) :=
    fun i => mms_attained (v i)
  choose p hp using hpart
  have hnn : ∀ y, 0 ≤ Alpha3.mms (v y) := fun y => mms_nonneg (hv y)
  rcases (hnn 0).eq_or_lt with h0 | h0
  · exact zero_case v hv p hp (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
      h0.symm
  rcases (hnn 1).eq_or_lt with h1 | h1
  · exact zero_case v hv p hp (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      h1.symm
  rcases (hnn 2).eq_or_lt with h2 | h2
  · exact zero_case v hv p hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      h2.symm
  have hpos : ∀ i, 0 < Alpha3.mms (v i) := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  by_contra hno
  push Not at hno
  let w : Values G := fun i => bundleScale 22 (v i) (p i)
  have hw : ∀ i g, 0 ≤ w i g := fun i g => bundleScale_nonneg (by norm_num) (hv i) g
  have hwp : ∀ k m, value (w k) (items (p k) m) = 21 + 1 := by
    intro k m
    rw [show (21 : ℝ) + 1 = 22 by norm_num]
    exact value_bundleScale 22 (v k) (p k) m (lt_of_lt_of_le (hpos k) (hp k m))
  have hst : ∀ a : Allocation G, ∃ i, value (w i) (items a i) < 21 := by
    intro a
    obtain ⟨i, hi⟩ := hno a
    refine ⟨i, ?_⟩
    have hle := value_bundleScale_le (c := 22) (by norm_num) (hv i) (hpos i) (hp i)
      (items a i)
    have : 22 / Alpha3.mms (v i) * value (v i) (items a i) < 21 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (hpos i)]; linarith
    exact lt_of_le_of_lt hle this
  have := stuck_gt21 w hw 21 p hwp hst
  linarith

end FairDivision.Alpha3.R2122

#print axioms FairDivision.Alpha3.R2122.mms_three_21_22
#print axioms FairDivision.Alpha3.R2122.stuck_gt21
#print axioms FairDivision.Alpha3.R2122.Pair.gt21
