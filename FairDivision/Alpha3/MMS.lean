import FairDivision.Alpha3.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The maximin share for three agents

`mms v` is the maximin share of a valuation `v` for three agents: the maximum, over all
partitions `q : Allocation G` of the goods into three (possibly empty) bundles, of the
value of the worst bundle `minBundle v q`.  Some partition attains it (`mms_attained`).
-/
namespace FairDivision.Alpha3
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Value of the worst bundle of partition `q` for valuation `v`. -/
noncomputable def minBundle (v : G → ℝ) (q : Allocation G) : ℝ :=
  (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩ (fun r => value v (items q r))

omit [DecidableEq G] in
theorem minBundle_le (v : G → ℝ) (q : Allocation G) (r : Fin 3) :
    minBundle v q ≤ value v (items q r) :=
  Finset.inf'_le _ (Finset.mem_univ r)

omit [DecidableEq G] in
theorem le_minBundle {v : G → ℝ} {q : Allocation G} {t : ℝ}
    (h : ∀ r, t ≤ value v (items q r)) : t ≤ minBundle v q :=
  Finset.le_inf' _ _ (fun r _ => h r)

/-- Unconstrained three-agent maximin share. -/
noncomputable def mms (v : G → ℝ) : ℝ :=
  (Finset.univ : Finset (Allocation G)).sup' ⟨fun _ => 0, Finset.mem_univ _⟩ (minBundle v)

theorem le_mms (v : G → ℝ) (q : Allocation G) : minBundle v q ≤ mms v :=
  Finset.le_sup' (minBundle v) (Finset.mem_univ q)

/-- Some partition attains the maximin share. -/
theorem mms_attained (v : G → ℝ) : ∃ q : Allocation G, ∀ r, mms v ≤ value v (items q r) := by
  obtain ⟨q, -, he⟩ := Finset.exists_mem_eq_sup'
    (⟨fun _ => 0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Allocation G)).Nonempty) (minBundle v)
  refine ⟨q, fun r => ?_⟩
  change (Finset.univ : Finset (Allocation G)).sup' _ _ ≤ _
  rw [he]
  exact minBundle_le v q r

/-- `mms v ≥ t` as soon as some partition has all bundles worth at least `t`. -/
theorem le_mms_of {v : G → ℝ} {q : Allocation G} {t : ℝ}
    (h : ∀ r, t ≤ value v (items q r)) : t ≤ mms v :=
  (le_minBundle h).trans (le_mms v q)

theorem mms_nonneg {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) : 0 ≤ mms v :=
  le_mms_of (q := fun _ => 0) (fun r => Finset.sum_nonneg (fun g _ => hv g))

end FairDivision.Alpha3
