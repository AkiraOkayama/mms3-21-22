import FairDivision.Alpha3.FNEnd
import FairDivision.Alpha3.R2122.Lemma3

/-!
# 21/22-MMS for three agents: the argument for stuck instances

Normalised setting: every agent `k` has a partition `p k` whose three bundles are each
worth `q + 1` to her; the instance is *stuck at `q`* if every allocation leaves some agent
below `q`.  Main statement `stuck_gt21`: a stuck instance has `q > 21`.

Steps (numbering as in the note `paper/mms3-21-22.tex`):
* F1 (`CutRule`, `cutRule_of_stuck`): if `a` accepts `S` and `b` accepts a disjoint `T`,
  the third agent rejects the rest.
* F2 (`f2`): for each owner the other two accept the same bundle (relabelled `0`) and
  reject the other two.
* Lemma 1 (`gap`): for an owner `o` and a bundle `K` that `o` accepts and the other two
  reject, every `S ⊆ Kᶜ` is rejected by both others or its complement in `Kᶜ` is.
* Lemma 2 (`claimA`, `nonG`, `gpair`): some pair `(r, c)` with third agent `t` is a
  *G pair*: `t` rejects `C₀ \ R₀`.  Uses all three partitions (inclusion–exclusion
  `bonferroni`).
* Grid facts (1)–(5) and Lemma 3 (`Lemma3.lean`) give `rowSmall` (Lemma 4); the transfer
  to `t` (`tIneq`, Lemma 5) and the swap of the two owners (`Pair.gt21`, Theorem 3) finish.

The statements and proofs were written with AI assistance; their review status is
stated in the section "Status and use of AI" of the note (`paper/mms3-21-22.tex`).
-/

namespace FairDivision.Alpha3.R2122
open scoped BigOperators
open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

/-! ## Set-value helpers -/

omit [Fintype G] in
theorem value_sdiff_eq (f : G → ℝ) (A B : Finset G) :
    value f (A \ B) = value f A - value f (A ∩ B) := by
  have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : A ∩ B ⊆ A)
  have e : A \ (A ∩ B) = A \ B := by
    ext g; simp only [mem_sdiff, mem_inter]; tauto
  rw [e] at h
  unfold value; linarith

omit [Fintype G] in
theorem value_sdiff_of_subset (f : G → ℝ) {S D : Finset G} (h : S ⊆ D) :
    value f (D \ S) = value f D - value f S := by
  have := Finset.sum_sdiff (f := f) h
  unfold value; linarith

/-- A set is split by the three bundles of a partition. -/
theorem value_split (f : G → ℝ) (p : Allocation G) (A : Finset G) :
    value f A = value f (items p 0 ∩ A) + value f (items p 1 ∩ A) +
      value f (items p 2 ∩ A) := by
  have h := Finset.sum_fiberwise A p f
  rw [Fin.sum_univ_three] at h
  have e : ∀ j, A.filter (fun g => p g = j) = items p j ∩ A := by
    intro j; ext g; simp [items, and_comm]
  simp only [e] at h
  unfold value; linarith

theorem value_total (f : G → ℝ) (p : Allocation G) :
    value f univ = value f (items p 0) + value f (items p 1) + value f (items p 2) :=
  value_three f p (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

/-- Inclusion–exclusion inequality for three sets and a nonnegative valuation. -/
theorem bonferroni {f : G → ℝ} (hf : ∀ g, 0 ≤ f g) (A B C : Finset G) :
    value f A + value f B + value f C ≤
      value f univ + value f (A ∩ B) + value f (A ∩ C) + value f (B ∩ C) := by
  have key : ∀ s : Finset G, value f s = ∑ g, (if g ∈ s then f g else 0) := by
    intro s; unfold value; rw [← Finset.sum_filter]; congr 1; ext g; simp
  rw [key A, key B, key C, key univ, key (A ∩ B), key (A ∩ C), key (B ∩ C)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have := hf g
  simp only [mem_inter, mem_univ]
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem fin3_ne0 {i : Fin 3} (h : i ≠ 0) : i = 1 ∨ i = 2 := by omega

theorem items_sub_compl (p : Allocation G) {i j : Fin 3} (h : i ≠ j) :
    items p i ⊆ univ \ items p j := by
  intro g hg
  simp only [mem_sdiff, mem_univ, true_and, mem_items] at hg ⊢
  rw [hg]; exact h

/-! ## F1: the cut rule -/

/-- **F1.** In a stuck instance, if `a` gets `S` and `b` gets a disjoint `T`, then `a`,
`b`, or the third agent `c` (who gets the rest) is below `q`. -/
def CutRule (w : Values G) (q : ℝ) : Prop :=
  ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ S T : Finset G, Disjoint S T →
    value (w a) S < q ∨ value (w b) T < q ∨ value (w c) (univ \ (S ∪ T)) < q

theorem cutRule_of_stuck {w : Values G} {q : ℝ}
    (hst : ∀ p : Allocation G, ∃ i, value (w i) (items p i) < q) : CutRule w q := by
  intro a b c hab hac hbc S T hST
  let p : Allocation G := fun g => if g ∈ S then a else if g ∈ T then b else c
  have hA : items p a = S := by
    ext g; simp only [mem_items, p]
    by_cases h1 : g ∈ S
    · simp [h1]
    · by_cases h2 : g ∈ T
      · simp [h1, h2, Ne.symm hab]
      · simp [h1, h2, Ne.symm hac]
  have hB : items p b = T := by
    ext g; simp only [mem_items, p]
    by_cases h1 : g ∈ S
    · have h2 : g ∉ T := Finset.disjoint_left.mp hST h1
      simp [h1, h2, hab]
    · by_cases h2 : g ∈ T
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm hbc]
  have hC : items p c = univ \ (S ∪ T) := by
    ext g; simp only [mem_items, p, mem_sdiff, mem_univ, true_and, mem_union]
    by_cases h1 : g ∈ S
    · simp [h1, hac]
    · by_cases h2 : g ∈ T
      · simp [h1, h2, hbc]
      · simp [h1, h2]
  obtain ⟨i, hi⟩ := hst p
  rcases third_cases hab hac hbc i with rfl | rfl | rfl
  · left; rwa [hA] at hi
  · right; left; rwa [hB] at hi
  · right; right; rwa [hC] at hi

/-! ## Lemma 1: the gap lemma -/

/-- **Lemma 1.** Owner `o` accepts `K`, the other two agents `a`, `b` reject it.  For
`S ⊆ Kᶜ`, either both `a` and `b` reject `S`, or both reject `Kᶜ \ S`. -/
theorem gap {w : Values G} {q : ℝ} (hcut : CutRule w q) {o a b : Fin 3}
    (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) {K : Finset G}
    (hoK : q ≤ value (w o) K) (haK : value (w a) K < q) (hbK : value (w b) K < q)
    (hat : value (w a) univ = 3 * q + 3) (hbt : value (w b) univ = 3 * q + 3)
    {S : Finset G} (hS : S ⊆ univ \ K) :
    (value (w a) S < q ∧ value (w b) S < q) ∨
    (value (w a) (univ \ K) - value (w a) S < q ∧
      value (w b) (univ \ K) - value (w b) S < q) := by
  have hdisj : Disjoint S ((univ \ K) \ S) := disjoint_sdiff
  have hrest : univ \ (S ∪ ((univ \ K) \ S)) = K := by
    rw [Finset.union_sdiff_of_subset hS]; ext g; simp
  have c1 := hcut a b o hab (Ne.symm hoa) (Ne.symm hob) S _ hdisj
  have c2 := hcut b a o (Ne.symm hab) (Ne.symm hob) (Ne.symm hoa) S _ hdisj
  rw [hrest, value_sdiff_of_subset _ hS] at c1 c2
  have hDa := value_complement (w a) K
  have hDb := value_complement (w b) K
  rcases c1 with h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr ⟨by linarith, by linarith⟩
    | (exfalso; linarith)

/-! ## The pair setting -/

/-- Two owners `r` (rows `items pR i`) and `c` (columns `items pC j`) and a third agent
`t`, after F2: bundles worth `q + 1` to their owner, bundles `1, 2` rejected by both
non-owners. -/
structure Pair (w : Values G) (q : ℝ) (r c t : Fin 3) (pR pC : Allocation G) : Prop where
  hrc : r ≠ c
  hrt : r ≠ t
  hct : c ≠ t
  hR : ∀ i, value (w r) (items pR i) = q + 1
  hC : ∀ j, value (w c) (items pC j) = q + 1
  ht : value (w t) univ = 3 * q + 3
  hcR : ∀ i, i ≠ 0 → value (w c) (items pR i) < q
  htR : ∀ i, i ≠ 0 → value (w t) (items pR i) < q
  hrC : ∀ j, j ≠ 0 → value (w r) (items pC j) < q
  htC : ∀ j, j ≠ 0 → value (w t) (items pC j) < q

theorem Pair.swap {w : Values G} {q : ℝ} {r c t : Fin 3} {pR pC : Allocation G}
    (H : Pair w q r c t pR pC) : Pair w q c r t pC pR :=
  ⟨Ne.symm H.hrc, H.hct, H.hrt, H.hC, H.hR, H.ht, H.hrC, H.htC, H.hcR, H.htR⟩

section PairLemmas
variable {w : Values G} {q : ℝ} {r c t : Fin 3} {pR pC : Allocation G}

theorem Pair.rt (H : Pair w q r c t pR pC) : value (w r) univ = 3 * q + 3 := by
  rw [value_total _ pR, H.hR 0, H.hR 1, H.hR 2]; ring

theorem Pair.ct (H : Pair w q r c t pR pC) : value (w c) univ = 3 * q + 3 := by
  rw [value_total _ pC, H.hC 0, H.hC 1, H.hC 2]; ring

/-- Lemma 1 with owner `c`, rejected column `k`, agents `a`, `b ∈ {r, t}`. -/
theorem Pair.gapC (H : Pair w q r c t pR pC) (hcut : CutRule w q) {k : Fin 3}
    (hk : k ≠ 0) {S : Finset G} (hS : S ⊆ univ \ items pC k) :
    (value (w r) S < q ∧ value (w t) S < q) ∨
    (value (w r) (univ \ items pC k) - value (w r) S < q ∧
      value (w t) (univ \ items pC k) - value (w t) S < q) :=
  gap hcut (Ne.symm H.hrc) H.hct H.hrt (by rw [H.hC k]; linarith) (H.hrC k hk) (H.htC k hk)
    H.rt H.ht hS

/-- Transfer of a rejection from `t` to `r` (and back) inside `Cₖᶜ`. -/
theorem Pair.t_to_r (H : Pair w q r c t pR pC) (hcut : CutRule w q) {k : Fin 3}
    (hk : k ≠ 0) {S : Finset G} (hS : S ⊆ univ \ items pC k)
    (h : value (w t) S < q) : value (w r) S < q := by
  have hD := value_complement (w t) (items pC k)
  have := H.htC k hk
  have := H.ht
  rcases H.gapC hcut hk hS with h1 | h1
  · exact h1.1
  · exfalso; linarith [h1.2]

theorem Pair.r_to_t (H : Pair w q r c t pR pC) (hcut : CutRule w q) {k : Fin 3}
    (hk : k ≠ 0) {S : Finset G} (hS : S ⊆ univ \ items pC k)
    (h : value (w r) S < q) : value (w t) S < q := by
  have hD := value_complement (w r) (items pC k)
  have := H.hrC k hk
  have := H.rt
  rcases H.gapC hcut hk hS with h1 | h1
  · exact h1.2
  · exfalso; linarith [h1.1]

theorem C0_sdiff_sub (pC : Allocation G) (A : Finset G) {k : Fin 3} (hk : k ≠ 0) :
    items pC 0 \ A ⊆ univ \ items pC k :=
  (sdiff_subset).trans (items_sub_compl pC (Ne.symm hk))

/-- `t` rejects `C₀ \ Rᵢ` for `i ≠ 0` (give `Rᵢ` to `r` and the rest to `c`). -/
theorem Pair.t_rej_C0_sdiff (H : Pair w q r c t pR pC) (hw : ∀ a g, 0 ≤ w a g)
    (hcut : CutRule w q) {i : Fin 3} (hi : i ≠ 0) :
    value (w t) (items pC 0 \ items pR i) < q := by
  have c1 := hcut r t c H.hrt H.hrc (Ne.symm H.hct) (items pR i) (items pC 0 \ items pR i)
    disjoint_sdiff
  have hU := value_complement (w c) (items pR i ∪ (items pC 0 \ items pR i))
  rw [value_union _ disjoint_sdiff] at hU
  have hm := value_mono (hw c) (sdiff_subset : items pC 0 \ items pR i ⊆ items pC 0)
  have := H.hcR i hi
  have := H.hC 0
  have := H.ct
  have := H.hR i
  rcases c1 with h | h | h
  · linarith
  · exact h
  · linarith

/-! ### Lemma 2 -/

/-- If `t` accepts `C₀ \ R₀` she also accepts `R₀ \ C₀`. -/
theorem Pair.claimA (H : Pair w q r c t pR pC) (hcut : CutRule w q)
    (h : q ≤ value (w t) (items pC 0 \ items pR 0)) :
    q ≤ value (w t) (items pR 0 \ items pC 0) := by
  have c1 := hcut r t c H.hrt H.hrc (Ne.symm H.hct) (items pR 0) (items pC 0 \ items pR 0)
    disjoint_sdiff
  have hU := value_complement (w c) (items pR 0 ∪ (items pC 0 \ items pR 0))
  rw [value_union _ disjoint_sdiff, value_sdiff_eq (w c) (items pC 0) (items pR 0)] at hU
  have hcR0 := value_total (w c) pR
  have := H.hcR 1 (by decide)
  have := H.hcR 2 (by decide)
  have := H.hC 0
  have := H.ct
  have := H.hR 0
  have hX : value (w c) (items pC 0 ∩ items pR 0) < value (w c) (items pR 0) - q - 2 := by
    rcases c1 with h1 | h1 | h1
    · linarith
    · linarith
    · linarith
  -- `c` accepts `R₀ \ C₀`, so `t` accepts it too (Lemma 1, owner `r`, `K = R₂`)
  have hS : items pR 0 \ items pC 0 ⊆ univ \ items pR 2 :=
    (sdiff_subset).trans (items_sub_compl pR (by decide))
  have hcS : value (w c) (items pR 0 \ items pC 0) = value (w c) (items pR 0) -
      value (w c) (items pC 0 ∩ items pR 0) := by
    rw [value_sdiff_eq, inter_comm]
  have hD := value_complement (w t) (items pR 2)
  have := H.htR 2 (by decide)
  have := H.ht
  rcases gap hcut H.hrc H.hrt H.hct (by rw [H.hR 2]; linarith) (H.hcR 2 (by decide))
      (H.htR 2 (by decide)) H.ct H.ht hS with h1 | h1
  · exfalso; linarith [h1.1]
  · linarith [h1.2]

/-- If `t` accepts `C₀ \ R₀`, then `r` and `t` value `X = R₀ ∩ C₀` below the deficit of
each rejected column. -/
theorem Pair.nonG (H : Pair w q r c t pR pC) (hcut : CutRule w q)
    (h : q ≤ value (w t) (items pC 0 \ items pR 0)) {j : Fin 3} (hj : j ≠ 0) :
    value (w r) (items pR 0 ∩ items pC 0) + value (w r) (items pC j) < q ∧
    value (w t) (items pR 0 ∩ items pC 0) + value (w t) (items pC j) < q := by
  obtain ⟨k, hk0, hkj⟩ : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j := by
    rcases fin3_ne0 hj with rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  have hS := C0_sdiff_sub pC (items pR 0) hk0
  have hr3 := value_three (w r) pC (i := k) (j := 0) (k := j) hk0 hkj (Ne.symm hj)
  have ht3 := value_three (w t) pC (i := k) (j := 0) (k := j) hk0 hkj (Ne.symm hj)
  have hrD := value_complement (w r) (items pC k)
  have htD := value_complement (w t) (items pC k)
  have e1 := value_sdiff_eq (w r) (items pC 0) (items pR 0)
  have e2 := value_sdiff_eq (w t) (items pC 0) (items pR 0)
  rw [inter_comm] at e1 e2
  rcases H.gapC hcut hk0 hS with h1 | h1
  · exfalso; linarith [h1.2]
  · constructor <;> linarith [h1.1, h1.2]

end PairLemmas

/-! ## F2 -/

theorem pick {a b : Fin 3 → ℝ} {q : ℝ} (ha : a 0 + a 1 + a 2 = 3 * q + 3)
    (hb : b 0 + b 1 + b 2 = 3 * q + 3) (h : ∀ m n, m ≠ n → a m < q ∨ b n < q) :
    ∃ m0, ∀ m, m ≠ m0 → a m < q ∧ b m < q := by
  have key : ∀ m0, q ≤ a m0 → (∀ n, n ≠ m0 → b n < q) → ∃ m0, ∀ m, m ≠ m0 → a m < q ∧ b m < q := by
    intro m0 h0 hb'
    refine ⟨m0, fun m hm => ⟨?_, hb' m hm⟩⟩
    have hbm0 : q ≤ b m0 := by
      by_contra hc
      push Not at hc
      have : ∀ n, b n < q := fun n => by
        by_cases hn : n = m0
        · rw [hn]; exact hc
        · exact hb' n hn
      linarith [this 0, this 1, this 2]
    exact (h m m0 hm).resolve_right (not_lt.mpr hbm0)
  have hex : ∃ m0, q ≤ a m0 := by
    by_contra hc
    push Not at hc
    linarith [hc 0, hc 1, hc 2]
  obtain ⟨m0, h0⟩ := hex
  exact key m0 h0 (fun n hn => (h m0 n (Ne.symm hn)).resolve_left (not_lt.mpr h0))

/-- **F2.** For each owner `k` the bundles can be relabelled so that both other agents
reject bundles `1` and `2`. -/
theorem f2 {w : Values G} {q : ℝ} (hcut : CutRule w q) (k : Fin 3) (p : Allocation G)
    (hp : ∀ m, value (w k) (items p m) = q + 1)
    (hot : ∀ i, value (w i) univ = 3 * q + 3) :
    ∃ P : Allocation G, (∀ m, value (w k) (items P m) = q + 1) ∧
      ∀ i, i ≠ k → ∀ m, m ≠ 0 → value (w i) (items P m) < q := by
  obtain ⟨i, j, hki, hkj, hij, hall⟩ : ∃ i j : Fin 3, k ≠ i ∧ k ≠ j ∧ i ≠ j ∧
      ∀ x, x ≠ k → x = i ∨ x = j := by
    fin_cases k
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  have hmn : ∀ m n, m ≠ n → value (w i) (items p m) < q ∨ value (w j) (items p n) < q := by
    intro m n hmn
    have c1 := hcut i j k hij (Ne.symm hki) (Ne.symm hkj) _ _ (items_disjoint p hmn)
    have hU := value_complement (w k) (items p m ∪ items p n)
    rw [value_union _ (items_disjoint p hmn), hp m, hp n,
      value_total (w k) p, hp 0, hp 1, hp 2] at hU
    rcases c1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
  have hai := value_total (w i) p
  have hbj := value_total (w j) p
  rw [hot] at hai hbj
  obtain ⟨m0, hm0⟩ := pick (a := fun m => value (w i) (items p m))
    (b := fun m => value (w j) (items p m)) hai.symm hbj.symm hmn
  refine ⟨fun g => Equiv.swap m0 0 (p g), fun m => ?_, fun x hx m hm => ?_⟩
  · rw [FNEnd.items_perm]; exact hp _
  · rw [FNEnd.items_perm, Equiv.symm_swap]
    have hne : Equiv.swap m0 0 m ≠ m0 := by
      intro h
      apply hm
      have := congrArg (Equiv.swap m0 0) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    rcases hall x hx with rfl | rfl
    · exact (hm0 _ hne).1
    · exact (hm0 _ hne).2

/-! ## Lemma 2: a G pair exists -/

theorem mkPair {w : Values G} {q : ℝ} (P : Fin 3 → Allocation G)
    (hP : ∀ k m, value (w k) (items (P k) m) = q + 1)
    (hrej : ∀ k i, i ≠ k → ∀ m, m ≠ 0 → value (w i) (items (P k) m) < q)
    {r c t : Fin 3} (hrc : r ≠ c) (hrt : r ≠ t) (hct : c ≠ t) :
    Pair w q r c t (P r) (P c) where
  hrc := hrc
  hrt := hrt
  hct := hct
  hR := hP r
  hC := hP c
  ht := by rw [value_total _ (P t), hP t 0, hP t 1, hP t 2]; ring
  hcR := hrej r c (Ne.symm hrc)
  htR := hrej r t (Ne.symm hrt)
  hrC := hrej c r hrc
  htC := hrej c t (Ne.symm hct)

/-- **Lemma 2.** Some pair is a G pair. -/
theorem gpair {w : Values G} {q : ℝ} (hw : ∀ a g, 0 ≤ w a g) (hcut : CutRule w q)
    (P : Fin 3 → Allocation G) (hP : ∀ k m, value (w k) (items (P k) m) = q + 1)
    (hrej : ∀ k i, i ≠ k → ∀ m, m ≠ 0 → value (w i) (items (P k) m) < q) :
    ∃ r c t : Fin 3, Pair w q r c t (P r) (P c) ∧
      value (w t) (items (P c) 0 \ items (P r) 0) < q := by
  by_contra hno
  push Not at hno
  have H012 := mkPair (w := w) P hP hrej (r := 0) (c := 1) (t := 2) (by decide) (by decide) (by decide)
  have H021 := mkPair (w := w) P hP hrej (r := 0) (c := 2) (t := 1) (by decide) (by decide) (by decide)
  have H210 := mkPair (w := w) P hP hrej (r := 2) (c := 1) (t := 0) (by decide) (by decide) (by decide)
  -- agent 0's bounds on the three overlaps
  have a1 := (H012.nonG hcut (hno 0 1 2 H012) (j := 2) (by decide)).1
  have a2 := (H021.nonG hcut (hno 0 2 1 H021) (j := 1) (by decide)).1
  have a3 := (H210.nonG hcut (hno 2 1 0 H210) (j := 1) (by decide)).2
  have hb := bonferroni (hw 0) (items (P 0) 0) (items (P 1) 0) (items (P 2) 0)
  have t1 := value_total (w 0) (P 1)
  have t2 := value_total (w 0) (P 2)
  have t0 := H012.rt
  have := hP 0 0
  have := hrej 2 0 (by decide) 2 (by decide)
  rw [inter_comm (items (P 1) 0) (items (P 2) 0)] at hb
  linarith

/-! ## Grid facts, Lemma 3, and the transfer to `t` -/

section Half
variable {w : Values G} {q : ℝ} {r c t : Fin 3} {pR pC : Allocation G}

/-- The gap (4)/(5) for subsets of a rejected column `j` (other rejected column `k`). -/
theorem Pair.colGap (H : Pair w q r c t pR pC) (hcut : CutRule w q) {j k : Fin 3}
    (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) (i : Fin 3) {Y : Finset G}
    (hY : Y ⊆ items pC j) :
    value (w r) Y < value (w r) (items pR i ∩ items pC 0) - (value (w r) (items pC 0) - q) ∨
    value (w r) (items pR i ∩ items pC 0) - (value (w r) (items pC 0) - q) + 3 +
      (q - value (w r) (items pC k)) < value (w r) Y := by
  have hdisj : Disjoint (items pC 0 \ items pR i) Y :=
    Finset.disjoint_of_subset_left sdiff_subset
      (Finset.disjoint_of_subset_right hY (items_disjoint pC (Ne.symm hj)))
  have hS : (items pC 0 \ items pR i) ∪ Y ⊆ univ \ items pC k :=
    Finset.union_subset (C0_sdiff_sub pC _ hk) (hY.trans (items_sub_compl pC hjk))
  have hv : value (w r) ((items pC 0 \ items pR i) ∪ Y) =
      value (w r) (items pC 0) - value (w r) (items pR i ∩ items pC 0) + value (w r) Y := by
    rw [value_union _ hdisj, value_sdiff_eq, inter_comm]
  have hD := value_complement (w r) (items pC k)
  have h3 := value_three (w r) pC (i := k) (j := 0) (k := j) hk (Ne.symm hjk) (Ne.symm hj)
  have := H.rt
  rcases H.gapC hcut hk hS with h1 | h1
  · left; linarith [h1.1]
  · right; linarith [h1.1]

theorem listGap {y0 y1 y2 cj P V : ℝ} (hs : y0 + y1 + y2 = cj)
    (h : ∀ Y, (Y = y0 ∨ Y = y1 ∨ Y = y2 ∨ Y = cj - y0 ∨ Y = cj - y1 ∨ Y = cj - y2 ∨
      Y = cj) → Y < P ∨ P + 3 + V < Y) :
    ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < P ∨ P + 3 + V < Y := by
  intro Y hY
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ (Or.inl rfl)
  · exact h _ (Or.inr (Or.inl rfl))
  · exact h _ (Or.inr (Or.inr (Or.inl rfl)))
  · have := h (cj - y2) (by tauto); rwa [show cj - y2 = y0 + y1 by linarith] at this
  · have := h (cj - y1) (by tauto); rwa [show cj - y1 = y0 + y2 by linarith] at this
  · have := h (cj - y0) (by tauto); rwa [show cj - y0 = y1 + y2 by linarith] at this
  · have := h cj (by tauto); rwa [show cj = y0 + y1 + y2 by linarith] at this

/-- The list form of (4)/(5) for column `j` and row `i`. -/
theorem Pair.colList (H : Pair w q r c t pR pC) (hcut : CutRule w q) {j k : Fin 3}
    (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) (i : Fin 3) :
    ∀ Y ∈ [value (w r) (items pR 0 ∩ items pC j), value (w r) (items pR 1 ∩ items pC j),
        value (w r) (items pR 2 ∩ items pC j),
        value (w r) (items pR 0 ∩ items pC j) + value (w r) (items pR 1 ∩ items pC j),
        value (w r) (items pR 0 ∩ items pC j) + value (w r) (items pR 2 ∩ items pC j),
        value (w r) (items pR 1 ∩ items pC j) + value (w r) (items pR 2 ∩ items pC j),
        value (w r) (items pR 0 ∩ items pC j) + value (w r) (items pR 1 ∩ items pC j) +
          value (w r) (items pR 2 ∩ items pC j)],
      Y < value (w r) (items pR i ∩ items pC 0) - (value (w r) (items pC 0) - q) ∨
      value (w r) (items pR i ∩ items pC 0) - (value (w r) (items pC 0) - q) + 3 +
        (q - value (w r) (items pC k)) < Y := by
  apply listGap (value_split (w r) pR (items pC j)).symm
  intro Y hY
  have sd : ∀ m, value (w r) (items pC j \ items pR m) =
      value (w r) (items pC j) - value (w r) (items pR m ∩ items pC j) := by
    intro m; rw [value_sdiff_eq, inter_comm]
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.colGap hcut hj hk hjk i inter_subset_right
  · exact H.colGap hcut hj hk hjk i inter_subset_right
  · exact H.colGap hcut hj hk hjk i inter_subset_right
  · rw [← sd]; exact H.colGap hcut hj hk hjk i sdiff_subset
  · rw [← sd]; exact H.colGap hcut hj hk hjk i sdiff_subset
  · rw [← sd]; exact H.colGap hcut hj hk hjk i sdiff_subset
  · exact H.colGap hcut hj hk hjk i subset_rfl

/-- (1): `x_i > 3 + u + v`, i.e. `r` rejects `C₀ \ Rᵢ`. -/
theorem Pair.xBound (H : Pair w q r c t pR pC) (hw : ∀ a g, 0 ≤ w a g) (hcut : CutRule w q)
    (hG : value (w t) (items pC 0 \ items pR 0) < q) (i : Fin 3) :
    value (w r) (items pC 0) - q < value (w r) (items pR i ∩ items pC 0) := by
  have ht : value (w t) (items pC 0 \ items pR i) < q := by
    by_cases hi : i = 0
    · rw [hi]; exact hG
    · exact H.t_rej_C0_sdiff hw hcut hi
  have := H.t_to_r hcut (k := 2) (by decide) (C0_sdiff_sub pC _ (by decide)) ht
  rw [value_sdiff_eq, inter_comm] at this
  linarith

/-- (1): `y_i > 1` (cells of a rejected column `j`). -/
theorem Pair.cellBound (H : Pair w q r c t pR pC) (hw : ∀ a g, 0 ≤ w a g)
    (hcut : CutRule w q) {j : Fin 3} (hj : j ≠ 0) (i : Fin 3) :
    1 < value (w r) (items pR i ∩ items pC j) := by
  have hS : items pR i \ items pC j ⊆ univ \ items pC j := by
    intro g hg; simp only [mem_sdiff, mem_univ, true_and] at hg ⊢; exact hg.2
  have hv := value_sdiff_eq (w r) (items pR i) (items pC j)
  have hD := value_complement (w r) (items pC j)
  have hnn : 0 ≤ value (w r) (items pR i ∩ items pC j) :=
    Finset.sum_nonneg (fun g _ => hw r g)
  have := H.hR i
  have := H.hC j
  have := H.hrC j hj
  have := H.rt
  rcases H.gapC hcut hj hS with h1 | h1
  · linarith [h1.1]
  · exfalso; linarith [h1.1]

/-- The transfer to `t`: if the cell `R₀ ∩ Cⱼ` is small for `r`, then `t` values every
`Rᵢ ∩ C₀` (`i ≠ 0`) more than `3` above it. -/
theorem Pair.tIneq (H : Pair w q r c t pR pC) (hcut : CutRule w q) {j k : Fin 3}
    (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k)
    (hs : ∀ i, i ≠ 0 → value (w r) (items pR 0 ∩ items pC j) <
      value (w r) (items pR i ∩ items pC 0) - (value (w r) (items pC 0) - q))
    (i : Fin 3) (hi : i ≠ 0) :
    value (w t) (items pR 0 ∩ items pC j) + 3 < value (w t) (items pR i ∩ items pC 0) := by
  have hY : items pR 0 ∩ items pC j ⊆ items pC j := inter_subset_right
  have hdisj : Disjoint (items pC 0 \ items pR i) (items pR 0 ∩ items pC j) :=
    Finset.disjoint_of_subset_left sdiff_subset
      (Finset.disjoint_of_subset_right hY (items_disjoint pC (Ne.symm hj)))
  have hS : (items pC 0 \ items pR i) ∪ (items pR 0 ∩ items pC j) ⊆ univ \ items pC k :=
    Finset.union_subset (C0_sdiff_sub pC _ hk) (hY.trans (items_sub_compl pC hjk))
  have hv : ∀ a, value (w a) ((items pC 0 \ items pR i) ∪ (items pR 0 ∩ items pC j)) =
      value (w a) (items pC 0) - value (w a) (items pR i ∩ items pC 0) +
        value (w a) (items pR 0 ∩ items pC j) := by
    intro a; rw [value_union _ hdisj, value_sdiff_eq, inter_comm (items pC 0)]
  have hr : value (w r) ((items pC 0 \ items pR i) ∪ (items pR 0 ∩ items pC j)) < q := by
    rw [hv]; linarith [hs i hi]
  have htS := H.r_to_t hcut hk hS hr
  rw [hv] at htS
  have := value_total (w t) pC
  have := H.ht
  have := H.htC 1 (by decide)
  have := H.htC 2 (by decide)
  linarith

/-- **One owner's half.**  For a G pair and `q ≤ 21`, some cell `R₀ ∩ Cⱼ` (`j ≠ 0`) is
worth to `t` more than `3` less than every `Rᵢ ∩ C₀` (`i ≠ 0`). -/
theorem Pair.half (H : Pair w q r c t pR pC) (hw : ∀ a g, 0 ≤ w a g) (hcut : CutRule w q)
    (hG : value (w t) (items pC 0 \ items pR 0) < q) (hq : q ≤ 21) :
    ∃ j : Fin 3, j ≠ 0 ∧ ∀ i : Fin 3, i ≠ 0 →
      value (w t) (items pR 0 ∩ items pC j) + 3 < value (w t) (items pR i ∩ items pC 0) := by
  have hx := H.xBound hw hcut hG
  have hrow := fun i => value_split (w r) pC (items pR i)
  have hcol0 := value_split (w r) pR (items pC 0)
  have hcol1 := value_split (w r) pR (items pC 1)
  have hcol2 := value_split (w r) pR (items pC 2)
  have htot := value_total (w r) pC
  have := H.rt
  have hc1 := H.hrC 1 (by decide)
  have hc2 := H.hrC 2 (by decide)
  have hRi := H.hR
  simp only [inter_comm (items pC _) (items pR _)] at hrow
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  rw [hRi] at r0 r1 r2
  have small := rowSmall
    (p0 := value (w r) (items pR 0 ∩ items pC 0) - (value (w r) (items pC 0) - q))
    (p1 := value (w r) (items pR 1 ∩ items pC 0) - (value (w r) (items pC 0) - q))
    (p2 := value (w r) (items pR 2 ∩ items pC 0) - (value (w r) (items pC 0) - q))
    (u := q - value (w r) (items pC 1)) (v := q - value (w r) (items pC 2))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (H.cellBound hw hcut (by decide) 0) (H.cellBound hw hcut (by decide) 1)
    (H.cellBound hw hcut (by decide) 2) (H.cellBound hw hcut (by decide) 0)
    (H.cellBound hw hcut (by decide) 1) (H.cellBound hw hcut (by decide) 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (H.colList hcut (j := 1) (k := 2) (by decide) (by decide) (by decide) 0)
    (H.colList hcut (j := 1) (k := 2) (by decide) (by decide) (by decide) 1)
    (H.colList hcut (j := 1) (k := 2) (by decide) (by decide) (by decide) 2)
    (H.colList hcut (j := 2) (k := 1) (by decide) (by decide) (by decide) 0)
    (H.colList hcut (j := 2) (k := 1) (by decide) (by decide) (by decide) 1)
    (H.colList hcut (j := 2) (k := 1) (by decide) (by decide) (by decide) 2) hq
  rcases small with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · refine ⟨1, by decide, H.tIneq hcut (k := 2) (by decide) (by decide) (by decide) ?_⟩
    intro i hi; rcases fin3_ne0 hi with rfl | rfl <;> assumption
  · refine ⟨2, by decide, H.tIneq hcut (k := 1) (by decide) (by decide) (by decide) ?_⟩
    intro i hi; rcases fin3_ne0 hi with rfl | rfl <;> assumption

end Half

/-! ## The two-partition statement and the main normalised statement -/

/-- **Two partitions suffice once a G pair is fixed.**  Owners `r` (rows) and `c`
(columns) with bundles worth `q + 1`, a third agent `t` known only through her total
`3q + 3`, the rejections of F2, the cut rule, and the G condition (`t` rejects `C₀ \ R₀`)
force `q > 21`.  This is sharp: the nine-cell example of the note satisfies all these
hypotheses for every `q > 21` (`Tight.tight_pair`, Proposition 4 of the note). -/
theorem Pair.gt21 {w : Values G} {q : ℝ} {r c t : Fin 3} {pR pC : Allocation G}
    (H : Pair w q r c t pR pC) (hw : ∀ a g, 0 ≤ w a g) (hcut : CutRule w q)
    (hG : value (w t) (items pC 0 \ items pR 0) < q) : 21 < q := by
  by_contra hq
  push Not at hq
  have hG' : value (w t) (items pR 0 \ items pC 0) < q := by
    by_contra h
    push Not at h
    exact absurd (H.swap.claimA hcut h) (not_le.mpr hG)
  obtain ⟨j, hj, h1⟩ := H.half hw hcut hG hq
  obtain ⟨i, hi, h2⟩ := H.swap.half hw hcut hG' hq
  have a := h1 i hi
  have b := h2 j hj
  rw [inter_comm] at b
  rw [inter_comm (items pC j)] at b
  linarith

/-- **Stuck instances have `q > 21`.**  Three agents with nonnegative additive values;
agent `k` has a partition `p k` into three bundles each worth `q + 1` to her.  If every
allocation leaves some agent below `q`, then `q > 21`. -/
theorem stuck_gt21 (w : Values G) (hw : ∀ a g, 0 ≤ w a g) (q : ℝ)
    (p : Fin 3 → Allocation G) (hp : ∀ k m, value (w k) (items (p k) m) = q + 1)
    (hst : ∀ a : Allocation G, ∃ i, value (w i) (items a i) < q) : 21 < q := by
  have hcut := cutRule_of_stuck hst
  have hot : ∀ i, value (w i) univ = 3 * q + 3 := by
    intro i; rw [value_total _ (p i), hp i 0, hp i 1, hp i 2]; ring
  have hF : ∀ k, ∃ P : Allocation G, (∀ m, value (w k) (items P m) = q + 1) ∧
      ∀ i, i ≠ k → ∀ m, m ≠ 0 → value (w i) (items P m) < q :=
    fun k => f2 hcut k (p k) (hp k) hot
  choose P hP hrej using hF
  obtain ⟨r, c, t, H, hG⟩ := gpair hw hcut P hP hrej
  exact H.gt21 hw hcut hG

end FairDivision.Alpha3.R2122
