import FairDivision.Alpha3.Basic

/-!
# Merging goods into atoms

Given a map `φ : G → H`, the merged valuation `mergeVal φ v` gives each `h : H` the total
value of its fibre.  An allocation `q` of `H` lifts to the allocation `q ∘ φ` of `G`, and
every bundle keeps its value (`value_lift`).
-/
namespace FairDivision.Alpha3
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Merged valuation: the value of atom `h` is the total value of its fibre. -/
def mergeVal (φ : G → H) (v : G → ℝ) : H → ℝ :=
  fun h => ∑ g ∈ Finset.univ.filter (fun g => φ g = h), v g

omit [DecidableEq G] [Fintype H] in
theorem mergeVal_nonneg (φ : G → H) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) (h : H) :
    0 ≤ mergeVal φ v h :=
  Finset.sum_nonneg (fun g _ => hv g)

omit [DecidableEq G] in
/-- Lifting: an allocation `q` of the merged instance and its lift `q ∘ φ`
give every bundle the same value. -/
theorem value_lift (φ : G → H) (v : G → ℝ) (q : Allocation H) (r : Fin 3) :
    value (mergeVal φ v) (items q r) = value v (items (q ∘ φ) r) := by
  unfold value mergeVal
  rw [← Finset.sum_fiberwise_of_maps_to (s := items (q ∘ φ) r) (t := items q r) (g := φ)
    (fun g hg => by simpa using hg)]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext g
  simp only [mem_items] at hh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_items, Function.comp_apply]
  constructor
  · rintro rfl; exact ⟨hh, rfl⟩
  · rintro ⟨-, h2⟩; exact h2

end FairDivision.Alpha3
