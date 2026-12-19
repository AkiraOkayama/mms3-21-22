import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Allocations and additive values for three agents

* `Allocation G := G → Fin 3`: an allocation of the finite set of goods `G` to the agents
  `0`, `1`, `2` (every good goes to exactly one agent; bundles may be empty).
* `Values G := Fin 3 → G → ℝ`: one valuation per agent.
* `items p i`: the bundle of agent `i` under `p`, i.e. the goods `g` with `p g = i`.
* `value v s := ∑ g ∈ s, v g`: the additive value of the set `s`.

For the nine-atom model (`G = Fin 9`, atoms in row-major order of a 3×3 grid),
`rowB r` and `colB c` are row `r + 1` and column `c + 1` of the grid (`r, c ∈ {0, 1, 2}`).
-/
namespace FairDivision.Alpha3
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

abbrev Allocation (G : Type*) := G → Fin 3
abbrev Values (G : Type*) := Fin 3 → G → ℝ

def items (p : Allocation G) (i : Fin 3) : Finset G :=
  Finset.univ.filter (fun g => p g = i)

def value (v : G → ℝ) (s : Finset G) : ℝ := ∑ g ∈ s, v g

omit [DecidableEq G] in
@[simp] theorem mem_items (p : Allocation G) (i : Fin 3) (g : G) :
    g ∈ items p i ↔ p g = i := by simp [items]

theorem items_disjoint (p : Allocation G) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (items p i) (items p j) := by
  simp only [Finset.disjoint_left, mem_items]
  intro g hi hj
  exact h (hi.symm.trans hj)

theorem third (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> first
  | exact ⟨0, by decide, by decide⟩
  | exact ⟨1, by decide, by decide⟩
  | exact ⟨2, by decide, by decide⟩

theorem third_cases {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : Fin 3) : t = i ∨ t = j ∨ t = k := by omega

theorem items_complement (p : Allocation G) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Finset.univ \ items p i = items p j ∪ items p k := by
  ext g
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_items, Finset.mem_union]
  have := third_cases hij hik hjk (p g)
  omega

omit [Fintype G] [DecidableEq G] in
theorem value_mono {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {s t : Finset G}
    (h : s ⊆ t) : value v s ≤ value v t := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv g)

omit [Fintype G] in
theorem value_union (v : G → ℝ) {s t : Finset G} (h : Disjoint s t) :
    value v (s ∪ t) = value v s + value v t := by
  exact Finset.sum_union h

theorem value_complement (v : G → ℝ) (s : Finset G) :
    value v (Finset.univ \ s) = value v Finset.univ - value v s := by
  have h := Finset.sum_sdiff (f := v) (show s ⊆ Finset.univ from Finset.subset_univ s)
  dsimp [value]
  linarith

theorem value_three (v : G → ℝ) (p : Allocation G) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    value v Finset.univ = value v (items p i) + value v (items p j) + value v (items p k) := by
  have h := value_complement v (items p i)
  rw [items_complement p hij hik hjk, value_union v (items_disjoint p hjk)] at h
  linarith

/-! ## The nine-atom grid -/

/-- Row `r + 1` of the 3×3 grid of atoms `Fin 9` (row-major order). -/
def rowB (r : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun i => (i : ℕ) / 3 = r)
/-- Column `c + 1` of the 3×3 grid of atoms `Fin 9` (row-major order). -/
def colB (c : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun i => (i : ℕ) % 3 = c)

end FairDivision.Alpha3
