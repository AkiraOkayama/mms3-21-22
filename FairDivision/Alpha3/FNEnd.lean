import FairDivision.Alpha3.FNShort
import FairDivision.Alpha3.Merge
import FairDivision.Alpha3.MMS
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From MILP9g to the 11/12 guarantee, end to end

Reference: U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items
to three agents*, arXiv:2205.05363v1 (FN below).
* `PS^i := v^i(M) / n` and `ρ-P⁺MM` (FN §1.2): the `P` agent is fixed in advance and gets
  at least her full proportional share, the two `M` agents get at least a `ρ` fraction of
  their MMS;
* FN Theorem 14 (§2.4): for three agents with additive valuations over goods there is a
  `ρ-P⁺MM` allocation with `ρ ≥ 11/12`.

The nine-atom core is `FNShort.fn_milp9g_short` (MILP9g in strict form, `z ≥ 11`).  This
file derives the guarantee for arbitrary instances from it; Section 4 of the accompanying
note (`paper/fn-short.tex`) describes the steps.
The statements and proofs were written with AI assistance; their review status is
stated in the section "Status and use of AI" of the note.

## Steps

* **Nine atoms.**  Fix MMS partitions `pR`, `pC` of R and C (`mms_attained`) and merge
  goods along `atom g = 3·pR g + pC g : Fin 9` (`mergeVal`).  An allocation `q` of the
  atoms lifts to `q ∘ atom` with the same bundle values (`value_lift`).  Empty atoms are
  allowed (value `0`).  U's partition is not needed (only her total).
* **Normalisation by per-bundle rescaling.**  Before merging, the value of a good `g` for R
  is multiplied by `12 / v_R(bundle of g in pR)`, so every row is worth exactly `12`; since
  every bundle is worth at least `MMS_R > 0`, every set gains at most a factor
  `12 / MMS_R` (`value_bundleScale_le`).  Same for C with columns; U is scaled globally to
  total `36`.  Thus a failing allocation of the goods (R below `11/12·MMS_R`, or C below
  `11/12·MMS_C`, or U below `PS_U`) becomes an atomic allocation with `R < 11` or `C < 11`
  or `U < 12`.
* **The endpoint `ρ = 11/12`, by finiteness.**  A strict failure at `u = 12` holds for each
  of the finitely many atomic allocations, hence with a uniform slack `δ ∈ (0,1]`
  (`uniform_slack`); multiplying all values by `μ = (12-δ)/12` gives a point of MILP9g
  (without (B2),(B3)) with `z = 11 - δ < 11` (`core9_strict`), contradicting the bound.
* **(B2), (B3) are derived, not assumed** (`fn_milp9g_noB23`).  From (B1) and (H) for the
  column allocations (R, U, C each take a whole column) exactly one column `j` has
  `R(c_j) > z`, and it is also the only column with `U(c_j) ≥ z+1` (`pick3`); likewise one
  row for C and U.  Permuting rows and columns (`via_perm`, nine explicit involutions of
  `Fin 9`) moves them to `r_1`, `c_1`, and the permuted point satisfies all hypotheses of
  `fn_milp9g_short`.  This uses (H) for all allocations.
* **Zero shares.**  If `MMS_R = 0` (resp. `MMS_C = 0`), cut-and-choose on C's (resp. R's)
  MMS partition with U choosing gives C (resp. R) her MMS and U her PS; if `PS_U = 0`,
  cut-and-choose on R's partition with C choosing (`cut_choose_exact`).
* **Tightness in the model.**  FN's instance of §3.3 with `z = 11` satisfies all
  hypotheses of `fn_milp9g_short192` (`fnTight_feasible192`), so `11` is the least `z`
  (`milp9g192_isLeast`).

## Main statements

* `mms_three_11_12`: three agents, non-negative additive values on any finite set of
  goods: some allocation gives every agent at least `11/12` of her maximin share `mms`.
* `fn_pplusmm` / `fn_pplusmm_any`: the `11/12-P⁺MM` form (agent `2`, resp. any
  prespecified agent `P`, gets her proportional share).
* `fn_milp9g_noB23`: MILP9g without the hypotheses (B2),(B3) (all allocations in (H)).
* `core9_strict`: the nine-atom statement used for the endpoint.
* `milp9g192_isLeast`: `11` is the least `z` of MILP9g with (H) for the 192 allocations.

Definitions: `Allocation`, `Values`, `items`, `value`, `rowB`, `colB` of
`FairDivision/Alpha3/Basic.lean`; the maximin share `mms` of `FairDivision/Alpha3/MMS.lean`
(maximum over all `G → Fin 3` of the least bundle value, empty bundles allowed).
-/

namespace FairDivision.Alpha3.FNEnd
open FairDivision.Alpha3.FNShort
open scoped BigOperators

/-! ## Part 1: the nine-atom model -/

/-- Relabelling atoms by an involution `π`. -/
theorem value_items_comp (f : Fin 9 → ℝ) (π : Fin 9 → Fin 9) (hπ : ∀ k, π (π k) = k)
    (q : Allocation (Fin 9)) (b : Fin 3) :
    value (fun k => f (π k)) (items q b) = value f (items (fun k => q (π k)) b) := by
  rw [value_items, value_items]
  let e : Fin 9 ≃ Fin 9 := ⟨π, π, hπ, hπ⟩
  exact Fintype.sum_equiv e _ _ (fun k => by simp [e, hπ])

theorem items_const0 : items (fun _ : Fin 9 => (0 : Fin 3)) 0 = Finset.univ := by
  ext k; simp [items]

/-- Pure arithmetic behind G3: if R values the three columns `a_j` (sum `3z+3`) and U
values them `b_j` (sum `3z+3`), and no column allocation gives R more than `z` and U at
least `z+1`, then one column `j` has every other column `≤ z` for R and `< z+1` for U. -/
theorem pick3 {a0 a1 a2 b0 b1 b2 z : ℝ} (ha : a0 + a1 + a2 = 3 * z + 3)
    (hb : b0 + b1 + b2 = 3 * z + 3)
    (h01 : a0 ≤ z ∨ b1 < z + 1) (h02 : a0 ≤ z ∨ b2 < z + 1)
    (h10 : a1 ≤ z ∨ b0 < z + 1) (h12 : a1 ≤ z ∨ b2 < z + 1)
    (h20 : a2 ≤ z ∨ b0 < z + 1) (h21 : a2 ≤ z ∨ b1 < z + 1) :
    (a1 ≤ z ∧ a2 ≤ z ∧ b1 < z + 1 ∧ b2 < z + 1) ∨
    (a0 ≤ z ∧ a2 ≤ z ∧ b0 < z + 1 ∧ b2 < z + 1) ∨
    (a0 ≤ z ∧ a1 ≤ z ∧ b0 < z + 1 ∧ b1 < z + 1) := by
  by_cases c0 : a0 ≤ z
  · by_cases c1 : a1 ≤ z
    · have c2 : ¬ a2 ≤ z := by intro h; linarith
      exact Or.inr (Or.inr ⟨c0, c1, h20.resolve_left c2, h21.resolve_left c2⟩)
    · have e0 := h10.resolve_left c1
      have e2 := h12.resolve_left c1
      have c2 : a2 ≤ z := h21.resolve_right (not_lt.mpr (by linarith))
      exact Or.inr (Or.inl ⟨c0, c2, e0, e2⟩)
  · have e1 := h01.resolve_left c0
    have e2 := h02.resolve_left c0
    have c1 : a1 ≤ z := h10.resolve_right (not_lt.mpr (by linarith))
    have c2 : a2 ≤ z := h20.resolve_right (not_lt.mpr (by linarith))
    exact Or.inl ⟨c1, c2, e1, e2⟩

/-- R takes column `cR`, U takes column `cU`, C takes the third column. -/
def colAlloc (cR cU : ℕ) : Allocation (Fin 9) :=
  fun k => if (k : ℕ) % 3 = cR then 0 else if (k : ℕ) % 3 = cU then 2 else 1

/-- C takes row `rC`, U takes row `rU`, R takes the third row. -/
def rowAlloc (rC rU : ℕ) : Allocation (Fin 9) :=
  fun k => if (k : ℕ) / 3 = rC then 1 else if (k : ℕ) / 3 = rU then 2 else 0

theorem items_colAlloc {cR cU : ℕ} (h1 : cR < 3) (h2 : cU < 3) (h3 : cR ≠ cU) :
    items (colAlloc cR cU) 0 = colB cR ∧ items (colAlloc cR cU) 2 = colB cU ∧
      items (colAlloc cR cU) 1 = colB (3 - cR - cU) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;>
    simp only [mem_items, colAlloc, colB, Finset.mem_filter, Finset.mem_univ, true_and] <;>
    split_ifs <;> simp_all <;> omega

theorem items_rowAlloc {rC rU : ℕ} (h1 : rC < 3) (h2 : rU < 3) (h3 : rC ≠ rU) :
    items (rowAlloc rC rU) 1 = rowB rC ∧ items (rowAlloc rC rU) 2 = rowB rU ∧
      items (rowAlloc rC rU) 0 = rowB (3 - rC - rU) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;>
    simp only [mem_items, rowAlloc, rowB, Finset.mem_filter, Finset.mem_univ, true_and] <;>
    split_ifs <;> simp_all <;> omega

/-- Moving the valuable row and column to `r_1`, `c_1` by an involution `π` of the
atoms (`w' a k = w a (π k)`): if the permuted point satisfies (B1)–(B3) (written out
atom by atom) and the original one satisfies (H) for all allocations, then `z ≥ 11`. -/
theorem via_perm (w : Fin 3 → Fin 9 → ℝ) (z : ℝ) (π : Fin 9 → Fin 9) (hπ : ∀ k, π (π k) = k)
    (hv : ∀ a i, 0 ≤ w a i) (hz : 0 ≤ z) (hUt : value (w 2) Finset.univ = 3 * z + 3)
    (hall : ∀ q : Allocation (Fin 9), value (w 0) (items q 0) ≤ z ∨
      value (w 1) (items q 1) ≤ z ∨ value (w 2) (items q 2) < z + 1)
    (r0 : w 0 (π 0) + w 0 (π 1) + w 0 (π 2) = z + 1)
    (r1 : w 0 (π 3) + w 0 (π 4) + w 0 (π 5) = z + 1)
    (r2 : w 0 (π 6) + w 0 (π 7) + w 0 (π 8) = z + 1)
    (c0 : w 1 (π 0) + w 1 (π 3) + w 1 (π 6) = z + 1)
    (c1 : w 1 (π 1) + w 1 (π 4) + w 1 (π 7) = z + 1)
    (c2 : w 1 (π 2) + w 1 (π 5) + w 1 (π 8) = z + 1)
    (rc1 : w 0 (π 1) + w 0 (π 4) + w 0 (π 7) ≤ z)
    (rc2 : w 0 (π 2) + w 0 (π 5) + w 0 (π 8) ≤ z)
    (cr1 : w 1 (π 3) + w 1 (π 4) + w 1 (π 5) ≤ z)
    (cr2 : w 1 (π 6) + w 1 (π 7) + w 1 (π 8) ≤ z)
    (ur1 : w 2 (π 3) + w 2 (π 4) + w 2 (π 5) < z + 1)
    (ur2 : w 2 (π 6) + w 2 (π 7) + w 2 (π 8) < z + 1)
    (uc1 : w 2 (π 1) + w 2 (π 4) + w 2 (π 7) < z + 1)
    (uc2 : w 2 (π 2) + w 2 (π 5) + w 2 (π 8) < z + 1) : 11 ≤ z := by
  have hUt' : value (fun k => w 2 (π k)) Finset.univ = 3 * z + 3 := by
    have h := value_items_comp (w 2) π hπ (fun _ => 0) 0
    simp only [items_const0] at h
    rw [h, hUt]
  refine fn_milp9g_short (fun a k => w a (π k)) z (fun a i => hv a _) hz ?_ ?_ ?_ ?_ ?_ hUt' ?_
  · intro r hr
    interval_cases r
    · rw [(value_rowB _).1]; exact r0
    · rw [(value_rowB _).2.1]; exact r1
    · rw [(value_rowB _).2.2]; exact r2
  · intro c hc
    interval_cases c
    · rw [(value_colB _).1]; exact c0
    · rw [(value_colB _).2.1]; exact c1
    · rw [(value_colB _).2.2]; exact c2
  · rw [(value_colB _).2.1, (value_colB _).2.2]; exact ⟨rc1, rc2⟩
  · rw [(value_rowB _).2.1, (value_rowB _).2.2]; exact ⟨cr1, cr2⟩
  · rw [(value_rowB _).2.1, (value_rowB _).2.2, (value_colB _).2.1, (value_colB _).2.2]
    exact ⟨ur1, ur2, uc1, uc2⟩
  · intro q
    rw [value_items_comp _ π hπ, value_items_comp _ π hπ, value_items_comp _ π hπ]
    exact hall _

set_option maxHeartbeats 4000000 in
-- nine relabelling cases, each with 14 `simp; linarith` goals over ~40 hypotheses
/-- **MILP9g without (B2), (B3).**
(B1) and (H) for *all* `3⁹` allocations already force `z ≥ 11`: the hypotheses (B2),
(B3) of `fn_milp9g_short` hold after relabelling rows and columns. -/
theorem fn_milp9g_noB23 (w : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hv : ∀ a i, 0 ≤ w a i) (hz : 0 ≤ z)
    (hR : ∀ r < 3, value (w 0) (rowB r) = z + 1)
    (hC : ∀ c < 3, value (w 1) (colB c) = z + 1)
    (hUt : value (w 2) Finset.univ = 3 * z + 3)
    (hall : ∀ q : Allocation (Fin 9), value (w 0) (items q 0) ≤ z ∨
      value (w 1) (items q 1) ≤ z ∨ value (w 2) (items q 2) < z + 1) :
    11 ≤ z := by
  have hcol : ∀ cR cU : ℕ, cR < 3 → cU < 3 → cR ≠ cU →
      value (w 0) (colB cR) ≤ z ∨ value (w 2) (colB cU) < z + 1 := by
    intro cR cU h1 h2 h3
    obtain ⟨e0, e2, e1⟩ := items_colAlloc h1 h2 h3
    rcases hall (colAlloc cR cU) with h | h | h
    · left; rwa [e0] at h
    · exfalso; rw [e1, hC _ (by omega)] at h; linarith
    · right; rwa [e2] at h
  have hrow : ∀ rC rU : ℕ, rC < 3 → rU < 3 → rC ≠ rU →
      value (w 1) (rowB rC) ≤ z ∨ value (w 2) (rowB rU) < z + 1 := by
    intro rC rU h1 h2 h3
    obtain ⟨e1, e2, e0⟩ := items_rowAlloc h1 h2 h3
    rcases hall (rowAlloc rC rU) with h | h | h
    · exfalso; rw [e0, hR _ (by omega)] at h; linarith
    · left; rwa [e1] at h
    · right; rwa [e2] at h
  have R0 := hR 0 (by norm_num)
  have R1 := hR 1 (by norm_num)
  have R2 := hR 2 (by norm_num)
  have C0 := hC 0 (by norm_num)
  have C1 := hC 1 (by norm_num)
  have C2 := hC 2 (by norm_num)
  obtain ⟨eRr0, eRr1, eRr2⟩ := value_rowB (w 0)
  obtain ⟨eRc0, eRc1, eRc2⟩ := value_colB (w 0)
  obtain ⟨eCr0, eCr1, eCr2⟩ := value_rowB (w 1)
  obtain ⟨eCc0, eCc1, eCc2⟩ := value_colB (w 1)
  obtain ⟨eUr0, eUr1, eUr2⟩ := value_rowB (w 2)
  obtain ⟨eUc0, eUc1, eUc2⟩ := value_colB (w 2)
  have eU := value_univ (w 2)
  have pc := pick3 (a0 := value (w 0) (colB 0)) (a1 := value (w 0) (colB 1))
    (a2 := value (w 0) (colB 2)) (b0 := value (w 2) (colB 0)) (b1 := value (w 2) (colB 1))
    (b2 := value (w 2) (colB 2)) (z := z) (by linarith) (by linarith)
    (hcol 0 1 (by norm_num) (by norm_num) (by norm_num))
    (hcol 0 2 (by norm_num) (by norm_num) (by norm_num))
    (hcol 1 0 (by norm_num) (by norm_num) (by norm_num))
    (hcol 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hcol 2 0 (by norm_num) (by norm_num) (by norm_num))
    (hcol 2 1 (by norm_num) (by norm_num) (by norm_num))
  have pr := pick3 (a0 := value (w 1) (rowB 0)) (a1 := value (w 1) (rowB 1))
    (a2 := value (w 1) (rowB 2)) (b0 := value (w 2) (rowB 0)) (b1 := value (w 2) (rowB 1))
    (b2 := value (w 2) (rowB 2)) (z := z) (by linarith) (by linarith)
    (hrow 0 1 (by norm_num) (by norm_num) (by norm_num))
    (hrow 0 2 (by norm_num) (by norm_num) (by norm_num))
    (hrow 1 0 (by norm_num) (by norm_num) (by norm_num))
    (hrow 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hrow 2 0 (by norm_num) (by norm_num) (by norm_num))
    (hrow 2 1 (by norm_num) (by norm_num) (by norm_num))
  -- `pc`: valuable column `j`; `pr`: valuable row `i`; `π` swaps row 0 ↔ i, column 0 ↔ j
  rcases pc with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases pr with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · exact via_perm w z ![0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![3, 4, 5, 0, 1, 2, 6, 7, 8] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![6, 7, 8, 3, 4, 5, 0, 1, 2] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![1, 0, 2, 4, 3, 5, 7, 6, 8] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![4, 3, 5, 1, 0, 2, 7, 6, 8] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![7, 6, 8, 4, 3, 5, 1, 0, 2] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![2, 1, 0, 5, 4, 3, 8, 7, 6] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![5, 4, 3, 2, 1, 0, 8, 7, 6] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
  · exact via_perm w z ![8, 7, 6, 5, 4, 3, 2, 1, 0] (by decide) hv hz hUt hall
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)

/-- G6, finiteness: a strict failure on finitely many allocations has a uniform slack. -/
theorem uniform_slack {α : Type*} [Fintype α] [Nonempty α] (f g h : α → ℝ)
    (H : ∀ q, f q < 11 ∨ g q < 11 ∨ h q < 12) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q, f q ≤ 11 - δ ∨ g q ≤ 11 - δ ∨ h q < 12 := by
  classical
  let d : α → ℝ := fun q =>
    if f q < 11 ∨ g q < 11 then min 1 (max (11 - f q) (11 - g q)) else 1
  have hd : ∀ q, 0 < d q ∧ d q ≤ 1 := by
    intro q
    simp only [d]
    split_ifs with hq
    · refine ⟨lt_min one_pos ?_, min_le_left _ _⟩
      rcases hq with hq | hq
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    · exact ⟨one_pos, le_refl _⟩
  have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne d, ?_, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; intro q _; exact (hd q).1
  · exact (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary α))).trans
      (hd (Classical.arbitrary α)).2
  · intro q
    have hle : Finset.univ.inf' hne d ≤ d q := Finset.inf'_le _ (Finset.mem_univ q)
    by_cases hq : f q < 11 ∨ g q < 11
    · simp only [d, hq, ite_true] at hle
      have h2 := hle.trans (min_le_right _ _)
      rcases le_max_iff.mp h2 with h3 | h3
      · left; linarith
      · right; left; linarith
    · rcases H q with h1 | h1 | h1
      · exact absurd (Or.inl h1) hq
      · exact absurd (Or.inr h1) hq
      · right; right; exact h1

theorem value_smul (μ : ℝ) (f : Fin 9 → ℝ) (S : Finset (Fin 9)) :
    value (fun k => μ * f k) S = μ * value f S := by
  simp only [value, Finset.mul_sum]

/-- **The nine-atom core at ρ = 11/12, strict form.**
No nonnegative point on the nine atoms has rows worth `12` for R, columns worth `12` for
C, total `36` for U, and every allocation giving R less than `11`, or C less than `11`,
or U less than `12`. -/
theorem core9_strict (w : Fin 3 → Fin 9 → ℝ) (hv : ∀ a i, 0 ≤ w a i)
    (hR : ∀ r < 3, value (w 0) (rowB r) = 12) (hC : ∀ c < 3, value (w 1) (colB c) = 12)
    (hUt : value (w 2) Finset.univ = 36)
    (hall : ∀ q : Allocation (Fin 9), value (w 0) (items q 0) < 11 ∨
      value (w 1) (items q 1) < 11 ∨ value (w 2) (items q 2) < 12) : False := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := uniform_slack _ _ _ hall
  set μ : ℝ := (12 - δ) / 12 with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hμ1 : μ ≤ 1 := by rw [hμ]; linarith
  have key := fn_milp9g_noB23 (fun a k => μ * w a k) (11 - δ)
    (fun a i => mul_nonneg hμ0.le (hv a i)) (by linarith)
    (fun r hr => by rw [value_smul, hR r hr, hμ]; ring)
    (fun c hc => by rw [value_smul, hC c hc, hμ]; ring)
    (by rw [value_smul, hUt, hμ]; ring)
    (fun q => by
      rw [value_smul, value_smul, value_smul]
      rcases hδ q with h | h | h
      · left; nlinarith
      · right; left; nlinarith
      · right; right
        have := mul_lt_mul_of_pos_left h hμ0
        have e : μ * 12 = 11 - δ + 1 := by rw [hμ]; ring
        linarith)
  linarith

/-! ## Part 2: from any instance to the nine atoms (G1, G2, G4, G5) -/

section General
variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The atom of a good: row = its bundle in `pR`, column = its bundle in `pC`. -/
def atom (pR pC : Allocation G) (g : G) : Fin 9 :=
  ⟨3 * (pR g : ℕ) + pC g, by have := (pR g).isLt; have := (pC g).isLt; omega⟩

omit [DecidableEq G] in
theorem value_mergeVal (φ : G → Fin 9) (f : G → ℝ) (S : Finset (Fin 9)) :
    value (mergeVal φ f) S = value f (Finset.univ.filter (fun g => φ g ∈ S)) := by
  unfold value mergeVal
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun g => φ g ∈ S)) (t := S)
    (g := φ) (fun g hg => (Finset.mem_filter.mp hg).2)]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨hk, rfl⟩
  · rintro ⟨-, h⟩; exact h

omit [DecidableEq G] in
theorem filter_atom_row (pR pC : Allocation G) (r : Fin 3) :
    Finset.univ.filter (fun g => atom pR pC g ∈ rowB r) = items pR r := by
  ext g
  have := (pC g).isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowB, atom, mem_items, Fin.ext_iff]
  omega

omit [DecidableEq G] in
theorem filter_atom_col (pR pC : Allocation G) (c : Fin 3) :
    Finset.univ.filter (fun g => atom pR pC g ∈ colB c) = items pC c := by
  ext g
  have := (pC g).isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, colB, atom, mem_items, Fin.ext_iff]
  omega

/-- Per-bundle rescaling: every good of bundle `r` of `p` is multiplied by
`c / v(bundle r)`, so that each bundle is worth `c` (G2). -/
noncomputable def bundleScale (c : ℝ) (f : G → ℝ) (p : Allocation G) : G → ℝ :=
  fun g => c * f g / value f (items p (p g))

omit [DecidableEq G] in
theorem value_bundleScale (c : ℝ) (f : G → ℝ) (p : Allocation G) (r : Fin 3)
    (hb : 0 < value f (items p r)) : value (bundleScale c f p) (items p r) = c := by
  have h1 : value (bundleScale c f p) (items p r) =
      (c / value f (items p r)) * value f (items p r) := by
    change ∑ g ∈ items p r, bundleScale c f p g =
      (c / value f (items p r)) * ∑ g ∈ items p r, f g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [mem_items] at hg
    change c * f g / value f (items p (p g)) = _
    rw [hg]
    ring
  rw [h1, div_mul_cancel₀ c hb.ne']

omit [DecidableEq G] in
/-- Rescaling loses at most the factor `c / m` when every bundle is worth `≥ m > 0`. -/
theorem value_bundleScale_le {c m : ℝ} {f : G → ℝ} {p : Allocation G} (hc : 0 ≤ c)
    (hf : ∀ g, 0 ≤ f g) (hm : 0 < m) (hp : ∀ r, m ≤ value f (items p r)) (S : Finset G) :
    value (bundleScale c f p) S ≤ c / m * value f S := by
  change ∑ g ∈ S, bundleScale c f p g ≤ c / m * ∑ g ∈ S, f g
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  have := div_le_div_of_nonneg_left (mul_nonneg hc (hf g)) hm (hp (p g))
  simp only [bundleScale]
  calc c * f g / value f (items p (p g)) ≤ c * f g / m := this
    _ = c / m * f g := by ring

omit [DecidableEq G] in
theorem bundleScale_nonneg {c : ℝ} {f : G → ℝ} {p : Allocation G} (hc : 0 ≤ c)
    (hf : ∀ g, 0 ≤ f g) (g : G) : 0 ≤ bundleScale c f p g := by
  unfold bundleScale
  exact div_nonneg (mul_nonneg hc (hf g)) (Finset.sum_nonneg (fun g _ => hf g))

omit [DecidableEq G] in
theorem items_perm (σ : Equiv.Perm (Fin 3)) (p : Allocation G) (i : Fin 3) :
    items (fun g => σ (p g)) i = items p (σ.symm i) := by
  ext g; simp [mem_items, Equiv.eq_symm_apply]

/-- Cut and choose (G5): agent `j` takes her favourite bundle of the partition `p`,
agent `i` another one. -/
theorem cut_choose_exact (f h : G → ℝ) (p : Allocation G) (m : ℝ)
    (hp : ∀ r, m ≤ value f (items p r)) (i j : Fin 3) :
    ∃ a : Allocation G, m ≤ value f (items a i) ∧
      value h Finset.univ ≤ 3 * value h (items a j) := by
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun r => value h (items p r))
    Finset.univ_nonempty
  refine ⟨fun g => Equiv.swap r j (p g), ?_, ?_⟩
  · rw [items_perm]; exact hp _
  · rw [items_perm, Equiv.symm_swap, Equiv.swap_apply_right,
      value_three h p (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
    have := hr 0 (Finset.mem_univ _)
    have := hr 1 (Finset.mem_univ _)
    have := hr 2 (Finset.mem_univ _)
    linarith

/-- The MMS is at most the proportional share. -/
theorem mms_le_ps (f : G → ℝ) : Alpha3.mms f ≤ value f Finset.univ / 3 := by
  obtain ⟨q, hq⟩ := mms_attained f
  rw [value_three f q (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  have := hq 0
  have := hq 1
  have := hq 2
  linarith

/-- **The 11/12-P⁺MM theorem, agent `2` prespecified** (Feige–Norkin, Theorem 14 in
§2.4, existence part).  Three agents with nonnegative additive valuations
`v 0`, `v 1`, `v 2` on any finite set of goods: some allocation gives agents `0` and `1`
at least `11/12` of their maximin share and agent `2` at least her proportional share
`v 2 (all goods) / 3`. -/
theorem fn_pplusmm (v : Values G) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : Allocation G, (11 / 12 : ℝ) * Alpha3.mms (v 0) ≤ value (v 0) (items a 0) ∧
      (11 / 12 : ℝ) * Alpha3.mms (v 1) ≤ value (v 1) (items a 1) ∧
      value (v 2) Finset.univ / 3 ≤ value (v 2) (items a 2) := by
  have hval : ∀ i (S : Finset G), 0 ≤ value (v i) S :=
    fun i S => Finset.sum_nonneg (fun g _ => hv i g)
  obtain ⟨pR, hpR⟩ := mms_attained (v 0)
  obtain ⟨pC, hpC⟩ := mms_attained (v 1)
  have hmR := mms_nonneg (hv 0)
  have hmC := mms_nonneg (hv 1)
  have hpsC := mms_le_ps (v 1)
  -- G5: degenerate shares
  rcases hmR.eq_or_lt with hR0 | hRpos
  · obtain ⟨a, ha1, ha2⟩ := cut_choose_exact (v 1) (v 2) pC _ hpC 1 2
    refine ⟨a, ?_, by linarith, by linarith⟩
    rw [← hR0, mul_zero]; exact hval 0 _
  rcases hmC.eq_or_lt with hC0 | hCpos
  · obtain ⟨a, ha1, ha2⟩ := cut_choose_exact (v 0) (v 2) pR _ hpR 0 2
    refine ⟨a, by linarith, ?_, by linarith⟩
    rw [← hC0, mul_zero]; exact hval 1 _
  rcases (hval 2 Finset.univ).eq_or_lt with hT0 | hTpos
  · obtain ⟨a, ha1, ha2⟩ := cut_choose_exact (v 0) (v 1) pR _ hpR 0 1
    refine ⟨a, by linarith, by linarith, ?_⟩
    rw [← hT0, zero_div]; exact hval 2 _
  -- main case: all shares positive
  by_contra hno
  push Not at hno
  set mR := Alpha3.mms (v 0) with hmRdef
  set mC := Alpha3.mms (v 1) with hmCdef
  set T := value (v 2) Finset.univ with hTdef
  -- G2/G4: rescaled valuations on the goods
  let v' : Values G := ![bundleScale 12 (v 0) pR, bundleScale 12 (v 1) pC,
    fun g => 36 * v 2 g / T]
  have hv' : ∀ i g, 0 ≤ v' i g := by
    intro i g
    fin_cases i
    · exact bundleScale_nonneg (by norm_num) (hv 0) g
    · exact bundleScale_nonneg (by norm_num) (hv 1) g
    · exact div_nonneg (mul_nonneg (by norm_num) (hv 2 g)) hTpos.le
  have hU' : ∀ S : Finset G, value (v' 2) S = 36 / T * value (v 2) S := by
    intro S
    change ∑ g ∈ S, 36 * v 2 g / T = 36 / T * ∑ g ∈ S, v 2 g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  -- G1: merge into the nine atoms
  let φ := atom pR pC
  let w : Fin 3 → Fin 9 → ℝ := fun i => mergeVal φ (v' i)
  apply core9_strict w (fun i k => mergeVal_nonneg φ (hv' i) k)
  · intro r hr
    change value (mergeVal φ (v' 0)) (rowB r) = 12
    rw [value_mergeVal]
    have := filter_atom_row pR pC ⟨r, hr⟩
    simp only at this
    rw [this]
    exact value_bundleScale 12 (v 0) pR _ (lt_of_lt_of_le hRpos (hpR _))
  · intro c hc
    change value (mergeVal φ (v' 1)) (colB c) = 12
    rw [value_mergeVal]
    have := filter_atom_col pR pC ⟨c, hc⟩
    simp only at this
    rw [this]
    exact value_bundleScale 12 (v 1) pC _ (lt_of_lt_of_le hCpos (hpC _))
  · change value (mergeVal φ (v' 2)) Finset.univ = 36
    rw [value_mergeVal, Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), hU', ← hTdef,
      div_mul_cancel₀ (36 : ℝ) hTpos.ne']
  · intro q
    change value (mergeVal φ (v' 0)) (items q 0) < 11 ∨
      value (mergeVal φ (v' 1)) (items q 1) < 11 ∨ value (mergeVal φ (v' 2)) (items q 2) < 12
    rw [value_lift, value_lift, value_lift]
    set a : Allocation G := q ∘ φ
    by_cases h0 : (11 / 12 : ℝ) * mR ≤ value (v 0) (items a 0)
    · by_cases h1 : (11 / 12 : ℝ) * mC ≤ value (v 1) (items a 1)
      · right; right
        have h2 := hno a h0 h1
        rw [hU']
        rw [div_mul_eq_mul_div, div_lt_iff₀ hTpos]
        linarith
      · right; left
        have hle := value_bundleScale_le (c := 12) (by norm_num) (hv 1) hCpos hpC (items a 1)
        have : 12 / mC * value (v 1) (items a 1) < 11 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hCpos]; linarith
        exact lt_of_le_of_lt hle this
    · left
      have hle := value_bundleScale_le (c := 12) (by norm_num) (hv 0) hRpos hpR (items a 0)
      have : 12 / mR * value (v 0) (items a 0) < 11 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hRpos]; linarith
      exact lt_of_le_of_lt hle this

/-- **The 11/12-P⁺MM theorem for any prespecified agent `P`** (Feige–Norkin, Theorem 14
in §2.4, existence part, with the definition of `ρ-P⁺MM` in §1.2).  For three
agents with nonnegative additive valuations on any finite set of goods and any agent
`P`, some allocation gives `P` at least her proportional share and each other agent at
least `11/12` of her maximin share. -/
theorem fn_pplusmm_any (v : Values G) (hv : ∀ i g, 0 ≤ v i g) (P : Fin 3) :
    ∃ a : Allocation G, value (v P) Finset.univ / 3 ≤ value (v P) (items a P) ∧
      ∀ i, i ≠ P → (11 / 12 : ℝ) * Alpha3.mms (v i) ≤ value (v i) (items a i) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap P 2
  obtain ⟨a, h0, h1, h2⟩ := fn_pplusmm (fun i => v (τ i)) (fun i g => hv _ g)
  have hτ2 : τ 2 = P := Equiv.swap_apply_right P 2
  have hτP : τ P = 2 := Equiv.swap_apply_left P 2
  have hττ : ∀ i, τ (τ i) = i := Equiv.swap_apply_self P 2
  refine ⟨fun g => τ (a g), ?_, ?_⟩
  · rw [items_perm, Equiv.symm_swap]
    change value (v P) Finset.univ / 3 ≤ value (v P) (items a (τ P))
    rw [hτP]
    simp only [hτ2] at h2
    exact h2
  · intro i hi
    rw [items_perm, Equiv.symm_swap]
    change (11 / 12 : ℝ) * Alpha3.mms (v i) ≤ value (v i) (items a (τ i))
    have hne : τ i ≠ 2 := fun h => hi (by rw [← hττ i, h, hτ2])
    have hcases : τ i = 0 ∨ τ i = 1 := by omega
    rcases hcases with h | h
    · rw [h]; have e : τ 0 = i := by rw [← h, hττ]
      simp only [e] at h0; exact h0
    · rw [h]; have e : τ 1 = i := by rw [← h, hττ]
      simp only [e] at h1; exact h1

/-- **11/12-MMS for three agents** (the MMS consequence of Feige–Norkin, Theorems 12
and 14).  Three agents with nonnegative additive valuations
on any finite set of goods: some allocation gives every agent at least `11/12` of her
(unconstrained) maximin share `FairDivision.Alpha3.mms`. -/
theorem mms_three_11_12 (v : Values G) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : Allocation G, ∀ i, (11 / 12 : ℝ) * Alpha3.mms (v i) ≤ value (v i) (items a i) := by
  obtain ⟨a, h0, h1, h2⟩ := fn_pplusmm v hv
  refine ⟨a, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · have := mms_le_ps (v 2)
    have := mms_nonneg (hv 2)
    change (11 / 12 : ℝ) * Alpha3.mms (v 2) ≤ value (v 2) (items a 2)
    linarith

end General

/-! ## Part 3: tightness of MILP9g -/

/-- The hypotheses of `FNShort.fn_milp9g_short192` as one predicate: a feasible point
`(v, z)` of MILP9g (strict form, (H) for the 192 allocations of FN §3.4). -/
def MILP9g192 (v : Fin 3 → Fin 9 → ℝ) (z : ℝ) : Prop :=
  (∀ a i, 0 ≤ v a i) ∧ 0 ≤ z ∧
  (∀ r < 3, value (v 0) (rowB r) = z + 1) ∧
  (∀ c < 3, value (v 1) (colB c) = z + 1) ∧
  (value (v 0) (colB 1) ≤ z ∧ value (v 0) (colB 2) ≤ z) ∧
  (value (v 1) (rowB 1) ≤ z ∧ value (v 1) (rowB 2) ≤ z) ∧
  (value (v 2) (rowB 1) < z + 1 ∧ value (v 2) (rowB 2) < z + 1 ∧
    value (v 2) (colB 1) < z + 1 ∧ value (v 2) (colB 2) < z + 1) ∧
  value (v 2) Finset.univ = 3 * z + 3 ∧
  (∀ q : Allocation (Fin 9), FNAlloc q → value (v 0) (items q 0) ≤ z ∨
    value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1)

/-- Feige–Norkin's instance of §3.3 (used there to prove Proposition 13), atoms in
row-major order. -/
noncomputable def fnTight : Fin 3 → Fin 9 → ℝ :=
  ![![0, 6, 6, 10, 1, 1, 4, 4, 4],
    ![0, 22 / 3, 20 / 3, 25 / 3, 1, 5 / 3, 11 / 3, 11 / 3, 11 / 3],
    ![0, 22 / 3, 22 / 3, 31 / 3, 0, 0, 11 / 3, 11 / 3, 11 / 3]]

theorem fin3_ne0 (x : Fin 3) (h : x ≠ 0) : x = 1 ∨ x = 2 := by omega

/-- (H) for the instance when R takes a bottom row (FN types 1–2; the condition that C
and U both meet `r_1` is not needed). -/
theorem fnTight_row (q : Allocation (Fin 9)) (r : ℕ) (hr : r = 1 ∨ r = 2)
    (h0 : items q 0 = rowB r) :
    value (fnTight 1) (items q 1) ≤ 11 ∨ value (fnTight 2) (items q 2) < 11 + 1 := by
  have hk : ∀ k, q k = 0 ↔ (k : ℕ) / 3 = r := fun k => by
    have := congrArg (k ∈ ·) h0
    simpa [rowB] using this
  rw [value_items, value_items, sum9, sum9]
  rcases hr with rfl | rfl
  · have q3 : q 3 = 0 := (hk 3).2 rfl
    have q4 : q 4 = 0 := (hk 4).2 rfl
    have q5 : q 5 = 0 := (hk 5).2 rfl
    rcases fin3_ne0 (q 0) (fun h => by simpa using (hk 0).1 h) with q0 | q0 <;>
    rcases fin3_ne0 (q 1) (fun h => by simpa using (hk 1).1 h) with q1 | q1 <;>
    rcases fin3_ne0 (q 2) (fun h => by simpa using (hk 2).1 h) with q2 | q2 <;>
    rcases fin3_ne0 (q 6) (fun h => by simpa using (hk 6).1 h) with q6 | q6 <;>
    rcases fin3_ne0 (q 7) (fun h => by simpa using (hk 7).1 h) with q7 | q7 <;>
    rcases fin3_ne0 (q 8) (fun h => by simpa using (hk 8).1 h) with q8 | q8 <;>
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, fnTight] <;> norm_num
  · have q6 : q 6 = 0 := (hk 6).2 rfl
    have q7 : q 7 = 0 := (hk 7).2 rfl
    have q8 : q 8 = 0 := (hk 8).2 rfl
    rcases fin3_ne0 (q 0) (fun h => by simpa using (hk 0).1 h) with q0 | q0 <;>
    rcases fin3_ne0 (q 1) (fun h => by simpa using (hk 1).1 h) with q1 | q1 <;>
    rcases fin3_ne0 (q 2) (fun h => by simpa using (hk 2).1 h) with q2 | q2 <;>
    rcases fin3_ne0 (q 3) (fun h => by simpa using (hk 3).1 h) with q3 | q3 <;>
    rcases fin3_ne0 (q 4) (fun h => by simpa using (hk 4).1 h) with q4 | q4 <;>
    rcases fin3_ne0 (q 5) (fun h => by simpa using (hk 5).1 h) with q5 | q5 <;>
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, fnTight] <;> norm_num

/-- (H) for the instance when C takes a right column (FN types 3–4). -/
theorem fnTight_col (q : Allocation (Fin 9)) (c : ℕ) (hc : c = 1 ∨ c = 2)
    (h1 : items q 1 = colB c) :
    value (fnTight 0) (items q 0) ≤ 11 ∨ value (fnTight 2) (items q 2) < 11 + 1 := by
  have hk : ∀ k, q k = 1 ↔ (k : ℕ) % 3 = c := fun k => by
    have := congrArg (k ∈ ·) h1
    simpa [colB] using this
  have ne1 : ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 := fun x h => by omega
  rw [value_items, value_items, sum9, sum9]
  rcases hc with rfl | rfl
  · have q1 : q 1 = 1 := (hk 1).2 rfl
    have q4 : q 4 = 1 := (hk 4).2 rfl
    have q7 : q 7 = 1 := (hk 7).2 rfl
    rcases ne1 (q 0) (fun h => by simpa using (hk 0).1 h) with q0 | q0 <;>
    rcases ne1 (q 2) (fun h => by simpa using (hk 2).1 h) with q2 | q2 <;>
    rcases ne1 (q 3) (fun h => by simpa using (hk 3).1 h) with q3 | q3 <;>
    rcases ne1 (q 5) (fun h => by simpa using (hk 5).1 h) with q5 | q5 <;>
    rcases ne1 (q 6) (fun h => by simpa using (hk 6).1 h) with q6 | q6 <;>
    rcases ne1 (q 8) (fun h => by simpa using (hk 8).1 h) with q8 | q8 <;>
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, fnTight] <;> norm_num
  · have q2 : q 2 = 1 := (hk 2).2 rfl
    have q5 : q 5 = 1 := (hk 5).2 rfl
    have q8 : q 8 = 1 := (hk 8).2 rfl
    rcases ne1 (q 0) (fun h => by simpa using (hk 0).1 h) with q0 | q0 <;>
    rcases ne1 (q 1) (fun h => by simpa using (hk 1).1 h) with q1 | q1 <;>
    rcases ne1 (q 3) (fun h => by simpa using (hk 3).1 h) with q3 | q3 <;>
    rcases ne1 (q 4) (fun h => by simpa using (hk 4).1 h) with q4 | q4 <;>
    rcases ne1 (q 6) (fun h => by simpa using (hk 6).1 h) with q6 | q6 <;>
    rcases ne1 (q 7) (fun h => by simpa using (hk 7).1 h) with q7 | q7 <;>
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, fnTight] <;> norm_num

/-- **`z = 11` is attained.**  Feige–Norkin's
§3.3 instance with `z = 11` is a feasible point of MILP9g (all hypotheses of
`fn_milp9g_short192`). -/
theorem fnTight_feasible192 : MILP9g192 fnTight 11 := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i; fin_cases a <;> fin_cases i <;> simp [fnTight] <;> norm_num
  · intro r hr; interval_cases r <;> simp [value_rowB, fnTight] <;> norm_num
  · intro c hc; interval_cases c <;> simp [value_colB, fnTight] <;> norm_num
  · simp [value_colB, fnTight]; norm_num
  · simp [value_rowB, fnTight]; norm_num
  · simp [value_rowB, value_colB, fnTight]; norm_num
  · rw [value_univ]; simp [fnTight]; norm_num
  · rintro q (⟨r, hr, h0, -, -⟩ | ⟨c, hc, h1, -, -⟩)
    · right; exact fnTight_row q r hr h0
    · rcases fnTight_col q c hc h1 with h | h
      · left; exact h
      · right; right; exact h

/-- **MILP9g has optimum exactly `z = 11`**: `11` is
the least `z` for which some `v` satisfies the hypotheses of `fn_milp9g_short192`. -/
theorem milp9g192_isLeast : IsLeast {z : ℝ | ∃ v, MILP9g192 v z} 11 := by
  refine ⟨⟨fnTight, fnTight_feasible192⟩, ?_⟩
  rintro z ⟨v, hv, hz, hR, hC, hRc, hCr, hU, hUt, hall⟩
  exact fn_milp9g_short192 v z hv hz hR hC hRc hCr hU hUt hall

end FairDivision.Alpha3.FNEnd
