import FairDivision.Alpha3.Basic

/-!
# A hand-verifiable proof of Feige–Norkin's MILP9G conclusion (`u ≥ 12`)

Reference: U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items
to three agents*, arXiv:2205.05363v1, §3.2 and §3.4.  Sections below refer to the
accompanying note (`paper/fn-short.tex`).
The statements and proofs were written with AI assistance; their review status is
stated in the section "Status and use of AI" of the note.

Main theorems:
* `fn_milp9g_short192`: Theorem 1 of the note.  The hypotheses (B1)–(B3) of MILP9g (the
  strict-inequality form of FN's MILP9G) and (H) for the 192 allocations of FN §3.4
  (`FNAlloc`) imply `z ≥ 11`;
* `fn_milp9g_short`: the same with (H) for all `3⁹` allocations (a corollary).

Proof (Section 2 of the note; found with AI assistance and checked by this file):
* Lemma 1 (agreement) `agr`, applied in `rowFacts` to the 21 splits of
  `r_1 ∪ X` of the form `(r_1 - {i}) ∪ S | {i} ∪ (X - S)` with `|S| ≤ 2`;
* Lemma 2 (forced rejections) and Lemma 3 (subset-sum gap `Gap`) are the outputs of
  `rowFacts`;
* the Theorem: case 1 `case1_core` (all `t_i ≥ 0`), case 2 `case2_core` (`t_1 < 0`),
  per side in `oneSide`, and the final 2×2 table in `fn_milp9g_short192`.

Atoms are `Fin 9` in row-major order (`rowB r`, `colB c` of `FairDivision/Alpha3/Basic.lean`):
the note's atom `k` is `k - 1` here.  Agents: `0 = R`, `1 = C`, `2 = U`; `u = z + 1`.
-/

namespace FairDivision.Alpha3.FNShort
open scoped BigOperators

/-! ## Arithmetic helpers -/

/-- `sel b x` is `x` if `b`, else `0` (value of a possibly absent atom). -/
def sel (b : Bool) (x : ℝ) : ℝ := if b then x else 0
@[simp] theorem sel_true (x : ℝ) : sel true x = x := rfl
@[simp] theorem sel_false (x : ℝ) : sel false x = 0 := rfl

/-- **Lemma 1 (agreement), arithmetic core.**  `A ⊔ B` is the part of `M` not held by
the owner; (H) for the two allocations `(A to C, B to U)` and `(B to C, A to U)` gives
`h1`, `h2`; `hc`, `hw` say C and U value `A ∪ B` above `2z` resp. `2u`.  Then C rejects
exactly the sides that U rejects, and at least one side is rejected. -/
theorem agr {cA cB wA wB z : ℝ} (h1 : cA ≤ z ∨ wB < z + 1) (h2 : cB ≤ z ∨ wA < z + 1)
    (hc : 2 * z < cA + cB) (hw : 2 * z + 2 < wA + wB) :
    (cA ≤ z ∨ cB ≤ z) ∧ (cA ≤ z → wA < z + 1) ∧ (cB ≤ z → wB < z + 1) ∧
    (wA < z + 1 → cA ≤ z) ∧ (wB < z + 1 → cB ≤ z) ∧ (wA < z + 1 → ¬ wB < z + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h1 with h | h
    · exact Or.inl h
    · rcases h2 with h' | h'
      · exact Or.inr h'
      · exfalso; linarith
  · intro h; rcases h2 with h' | h'
    · exfalso; linarith
    · exact h'
  · intro h; rcases h1 with h' | h'
    · exfalso; linarith
    · exact h'
  · intro h; rcases h1 with h' | h'
    · exact h'
    · exfalso; linarith
  · intro h; rcases h2 with h' | h'
    · exact h'
    · exfalso; linarith
  · intro h h'; linarith

/-- The forbidden interval of Lemma 3: `x ∉ (t, t + g + 2)`. -/
def Gap (t g x : ℝ) : Prop := x ≤ t ∨ t + g + 2 ≤ x

theorem gapOf {P Q : Prop} {t g x : ℝ} (h : P ∨ Q) (h1 : P → x ≤ t)
    (h2 : Q → t + g + 2 ≤ x) : Gap t g x := h.imp h1 h2

theorem Gap.comm {t g x y : ℝ} (h : Gap t g (x + y)) : Gap t g (y + x) := by
  rwa [add_comm] at h


/-! ## Lemmas 1–3 for one bottom row

Row `X = (x0, x1, x2)` is split together with the top row `(a0, a1, a2)` between C and U
while the owner holds the other bottom row `Y = (y0, y1, y2)`.  `e = u - C(Y)`,
`s = d + e` and `t_i = a_i - s - 1` as in Lemma 3 of the note. -/
theorem rowFacts (a0 a1 a2 x0 x1 x2 y0 y1 y2 wa0 wa1 wa2 wx0 wx1 wx2 wy0 wy1 wy2 z s e t0 t1 t2 : ℝ)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hwa0 : 0 ≤ wa0) (hwy1 : 0 ≤ wy1) (hwy2 : 0 ≤ wy2)
    (col0 : a0 + x0 + y0 = z + 1) (col1 : a1 + x1 + y1 = z + 1) (col2 : a2 + x2 + y2 = z + 1)
    (hy : y0 + y1 + y2 ≤ z)
    (hwt : wa0 + wa1 + wa2 + wx0 + wx1 + wx2 + wy0 + wy1 + wy2 = 3 * z + 3)
    (hwy : wy0 + wy1 + wy2 < z + 1)
    (hwc1 : wa1 + wx1 + wy1 < z + 1) (hwc2 : wa2 + wx2 + wy2 < z + 1)
    (hall : ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 a0 + sel m1 a1 + sel m2 a2 + sel m3 x0 + sel m4 x1 + sel m5 x2 ≤ z ∨
      sel (!m0) wa0 + sel (!m1) wa1 + sel (!m2) wa2 + sel (!m3) wx0 + sel (!m4) wx1 +
        sel (!m5) wx2 < z + 1)
    (hs : s = (z + 1 - (x0 + x1 + x2)) + (z + 1 - (y0 + y1 + y2)))
    (he : e = z + 1 - (y0 + y1 + y2))
    (ht0 : t0 = a0 - s - 1) (ht1 : t1 = a1 - s - 1) (ht2 : t2 = a2 - s - 1) :

    Gap t0 e (0) ∧
    Gap t0 e (x0) ∧
    Gap t0 e (x1) ∧
    Gap t0 e (x2) ∧
    Gap t0 e (x0 + x1) ∧
    Gap t0 e (x0 + x2) ∧
    Gap t0 e (x1 + x2) ∧
    Gap t1 e (0) ∧
    Gap t1 e (x0) ∧
    Gap t1 e (x1) ∧
    Gap t1 e (x2) ∧
    Gap t1 e (x0 + x1) ∧
    Gap t1 e (x0 + x2) ∧
    Gap t1 e (x1 + x2) ∧
    Gap t2 e (0) ∧
    Gap t2 e (x0) ∧
    Gap t2 e (x1) ∧
    Gap t2 e (x2) ∧
    Gap t2 e (x0 + x1) ∧
    Gap t2 e (x0 + x2) ∧
    Gap t2 e (x1 + x2) ∧
    wa0 + wx0 < z + 1 ∧
    a0 + x0 ≤ z ∧
    a1 + x1 ≤ z ∧
    a2 + x2 ≤ z ∧
    (wa0 + wa1 < z + 1 → a0 + a1 ≤ z) ∧
    (wa0 + wa2 < z + 1 → a0 + a2 ≤ z) ∧
    (x0 ≤ t2 → wa1 + wx0 < z + 1) ∧
    (x0 ≤ t1 → wa2 + wx0 < z + 1) ∧
    (x1 + x2 ≤ t1 → ¬ wa1 + wx0 < z + 1) ∧
    (x1 + x2 ≤ t2 → ¬ wa2 + wx0 < z + 1) := by
  have h1_0_e := hall false true true false false false rfl rfl
  have h2_0_e := hall true false false true true true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_e h2_0_e
  have A_0_e := agr h1_0_e h2_0_e (by linarith) (by linarith)
  have G_0_e : Gap t0 e (0) := gapOf A_0_e.1 (fun h => by linarith) (fun h => by linarith)
  have h1_0_0 := hall false true true true false false rfl rfl
  have h2_0_0 := hall true false false false true true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_0 h2_0_0
  have A_0_0 := agr h1_0_0 h2_0_0 (by linarith) (by linarith)
  have G_0_0 : Gap t0 e (x0) := gapOf A_0_0.1 (fun h => by linarith) (fun h => by linarith)
  have h1_0_1 := hall false true true false true false rfl rfl
  have h2_0_1 := hall true false false true false true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_1 h2_0_1
  have A_0_1 := agr h1_0_1 h2_0_1 (by linarith) (by linarith)
  have G_0_1 : Gap t0 e (x1) := gapOf A_0_1.1 (fun h => by linarith) (fun h => by linarith)
  have h1_0_2 := hall false true true false false true rfl rfl
  have h2_0_2 := hall true false false true true false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_2 h2_0_2
  have A_0_2 := agr h1_0_2 h2_0_2 (by linarith) (by linarith)
  have G_0_2 : Gap t0 e (x2) := gapOf A_0_2.1 (fun h => by linarith) (fun h => by linarith)
  have h1_0_01 := hall false true true true true false rfl rfl
  have h2_0_01 := hall true false false false false true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_01 h2_0_01
  have A_0_01 := agr h1_0_01 h2_0_01 (by linarith) (by linarith)
  have G_0_01 : Gap t0 e (x0 + x1) := gapOf A_0_01.1 (fun h => by linarith) (fun h => by linarith)
  have h1_0_02 := hall false true true true false true rfl rfl
  have h2_0_02 := hall true false false false true false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_02 h2_0_02
  have A_0_02 := agr h1_0_02 h2_0_02 (by linarith) (by linarith)
  have G_0_02 : Gap t0 e (x0 + x2) := gapOf A_0_02.1 (fun h => by linarith) (fun h => by linarith)
  have h1_0_12 := hall false true true false true true rfl rfl
  have h2_0_12 := hall true false false true false false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_0_12 h2_0_12
  have A_0_12 := agr h1_0_12 h2_0_12 (by linarith) (by linarith)
  have G_0_12 : Gap t0 e (x1 + x2) := gapOf A_0_12.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_e := hall true false true false false false rfl rfl
  have h2_1_e := hall false true false true true true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_e h2_1_e
  have A_1_e := agr h1_1_e h2_1_e (by linarith) (by linarith)
  have G_1_e : Gap t1 e (0) := gapOf A_1_e.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_0 := hall true false true true false false rfl rfl
  have h2_1_0 := hall false true false false true true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_0 h2_1_0
  have A_1_0 := agr h1_1_0 h2_1_0 (by linarith) (by linarith)
  have G_1_0 : Gap t1 e (x0) := gapOf A_1_0.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_1 := hall true false true false true false rfl rfl
  have h2_1_1 := hall false true false true false true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_1 h2_1_1
  have A_1_1 := agr h1_1_1 h2_1_1 (by linarith) (by linarith)
  have G_1_1 : Gap t1 e (x1) := gapOf A_1_1.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_2 := hall true false true false false true rfl rfl
  have h2_1_2 := hall false true false true true false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_2 h2_1_2
  have A_1_2 := agr h1_1_2 h2_1_2 (by linarith) (by linarith)
  have G_1_2 : Gap t1 e (x2) := gapOf A_1_2.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_01 := hall true false true true true false rfl rfl
  have h2_1_01 := hall false true false false false true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_01 h2_1_01
  have A_1_01 := agr h1_1_01 h2_1_01 (by linarith) (by linarith)
  have G_1_01 : Gap t1 e (x0 + x1) := gapOf A_1_01.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_02 := hall true false true true false true rfl rfl
  have h2_1_02 := hall false true false false true false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_02 h2_1_02
  have A_1_02 := agr h1_1_02 h2_1_02 (by linarith) (by linarith)
  have G_1_02 : Gap t1 e (x0 + x2) := gapOf A_1_02.1 (fun h => by linarith) (fun h => by linarith)
  have h1_1_12 := hall true false true false true true rfl rfl
  have h2_1_12 := hall false true false true false false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_1_12 h2_1_12
  have A_1_12 := agr h1_1_12 h2_1_12 (by linarith) (by linarith)
  have G_1_12 : Gap t1 e (x1 + x2) := gapOf A_1_12.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_e := hall true true false false false false rfl rfl
  have h2_2_e := hall false false true true true true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_e h2_2_e
  have A_2_e := agr h1_2_e h2_2_e (by linarith) (by linarith)
  have G_2_e : Gap t2 e (0) := gapOf A_2_e.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_0 := hall true true false true false false rfl rfl
  have h2_2_0 := hall false false true false true true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_0 h2_2_0
  have A_2_0 := agr h1_2_0 h2_2_0 (by linarith) (by linarith)
  have G_2_0 : Gap t2 e (x0) := gapOf A_2_0.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_1 := hall true true false false true false rfl rfl
  have h2_2_1 := hall false false true true false true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_1 h2_2_1
  have A_2_1 := agr h1_2_1 h2_2_1 (by linarith) (by linarith)
  have G_2_1 : Gap t2 e (x1) := gapOf A_2_1.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_2 := hall true true false false false true rfl rfl
  have h2_2_2 := hall false false true true true false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_2 h2_2_2
  have A_2_2 := agr h1_2_2 h2_2_2 (by linarith) (by linarith)
  have G_2_2 : Gap t2 e (x2) := gapOf A_2_2.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_01 := hall true true false true true false rfl rfl
  have h2_2_01 := hall false false true false false true rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_01 h2_2_01
  have A_2_01 := agr h1_2_01 h2_2_01 (by linarith) (by linarith)
  have G_2_01 : Gap t2 e (x0 + x1) := gapOf A_2_01.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_02 := hall true true false true false true rfl rfl
  have h2_2_02 := hall false false true false true false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_02 h2_2_02
  have A_2_02 := agr h1_2_02 h2_2_02 (by linarith) (by linarith)
  have G_2_02 : Gap t2 e (x0 + x2) := gapOf A_2_02.1 (fun h => by linarith) (fun h => by linarith)
  have h1_2_12 := hall true true false false true true rfl rfl
  have h2_2_12 := hall false false true true false false rfl rfl
  simp only [sel_true, sel_false, Bool.not_true, Bool.not_false, zero_add, add_zero] at h1_2_12 h2_2_12
  have A_2_12 := agr h1_2_12 h2_2_12 (by linarith) (by linarith)
  have G_2_12 : Gap t2 e (x1 + x2) := gapOf A_2_12.1 (fun h => by linarith) (fun h => by linarith)
  have L0 : a0 + x0 ≤ z := by
    rcases A_0_12.1 with h | h
    · exfalso; linarith
    · exact h
  have L1 : a1 + x1 ≤ z := A_1_02.2.2.2.2.1 (by linarith)
  have L2 : a2 + x2 ≤ z := A_2_01.2.2.2.2.1 (by linarith)
  refine ⟨G_0_e, G_0_0, G_0_1, G_0_2, G_0_01, G_0_02, G_0_12, G_1_e, G_1_0, G_1_1, G_1_2, G_1_01, G_1_02, G_1_12, G_2_e, G_2_0, G_2_1, G_2_2, G_2_01, G_2_02, G_2_12, A_0_12.2.2.1 L0, L0, L1, L2, A_2_e.2.2.2.1, A_1_e.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro h; have := A_2_0.2.1 (by linarith); linarith
  · intro h; have := A_1_0.2.1 (by linarith); linarith
  · intro h; exact A_1_12.2.2.2.2.2 (A_1_12.2.1 (by linarith))
  · intro h; exact A_2_12.2.2.2.2.2 (A_2_12.2.1 (by linarith))

/-! ## The Theorem, case 1 (`t_1, t_2, t_3 ≥ 0`), sorted `l ≤ m ≤ h`

Column `j` here is the column of the `j`-th smallest `t`; its two bottom atoms sum to
`s + 2 + (the other two t's)`. -/
theorem case1_core (l m h d e x1 x2 x3 y1 y2 y3 : ℝ)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hl : 0 ≤ l) (hlm : l ≤ m) (hmh : m ≤ h)
    (hsum : l + m + h + 2 * (d + e) + 3 < 12)
    (hx1 : 1 ≤ x1) (hx2 : 1 ≤ x2) (hx3 : 1 ≤ x3) (hy1 : 1 ≤ y1) (hy2 : 1 ≤ y2) (hy3 : 1 ≤ y3)
    (hc1 : x1 + y1 = d + e + 2 + m + h) (hc2 : x2 + y2 = d + e + 2 + l + h)
    (hc3 : x3 + y3 = d + e + 2 + l + m)
    (gx1 : Gap l e x1) (gx2 : Gap l e x2) (gx3 : Gap l e x3)
    (gx12 : Gap l e (x1 + x2)) (gx13 : Gap l e (x1 + x3)) (gx23 : Gap l e (x2 + x3))
    (gy1 : Gap l d y1) (gy2 : Gap l d y2) (gy3 : Gap l d y3)
    (gy12 : Gap l d (y1 + y2)) (gy13 : Gap l d (y1 + y3)) (gy23 : Gap l d (y2 + y3))
    (gmx3 : Gap m e x3) (gmy3 : Gap m d y3) : False := by
  unfold Gap at *
  by_cases hl1 : l < 1
  · -- every bottom atom is `≥ 1 > l`, hence `≥ l + 3 > m`; column `h` overflows
    rcases gx3 with a | a <;> rcases gy3 with b | b <;> rcases gmx3 with c | c <;>
      rcases gmy3 with f | f <;> linarith
  · push Not at hl1
    -- `1 ≤ l < 5/3`: no bottom row has two atoms `≤ l`
    have nx12 : ¬ (x1 ≤ l ∧ x2 ≤ l) := fun ⟨a, b⟩ => by rcases gx12 with c | c <;> linarith
    have nx13 : ¬ (x1 ≤ l ∧ x3 ≤ l) := fun ⟨a, b⟩ => by rcases gx13 with c | c <;> linarith
    have nx23 : ¬ (x2 ≤ l ∧ x3 ≤ l) := fun ⟨a, b⟩ => by rcases gx23 with c | c <;> linarith
    have ny12 : ¬ (y1 ≤ l ∧ y2 ≤ l) := fun ⟨a, b⟩ => by rcases gy12 with c | c <;> linarith
    have ny13 : ¬ (y1 ≤ l ∧ y3 ≤ l) := fun ⟨a, b⟩ => by rcases gy13 with c | c <;> linarith
    have ny23 : ¬ (y2 ≤ l ∧ y3 ≤ l) := fun ⟨a, b⟩ => by rcases gy23 with c | c <;> linarith
    -- so some column has both bottom atoms `> l`, and its sum is too large
    rcases gx1 with a1 | a1 <;> rcases gx2 with a2 | a2 <;> rcases gx3 with a3 | a3 <;>
      rcases gy1 with b1 | b1 <;> rcases gy2 with b2 | b2 <;> rcases gy3 with b3 | b3 <;>
      first
      | exact nx12 ⟨a1, a2⟩ | exact nx13 ⟨a1, a3⟩ | exact nx23 ⟨a2, a3⟩
      | exact ny12 ⟨b1, b2⟩ | exact ny13 ⟨b1, b3⟩ | exact ny23 ⟨b2, b3⟩
      | linarith

/-- **The Theorem, case 2** (`t_1 < 0`), with `p = t_P ≤ q = t_Q` for the two other
columns.  Column `P` has bottom sum `a + q + 1`, column `Q` has `a + p + 1`;
`D = xP + xQ`, `E = yP + yQ`.  Conclusion: in one bottom row the first atom and in the
other row the remaining pair are both `≤ p`. -/
theorem case2_core (t a p q d e x1 xP xQ y1 yP yQ : ℝ)
    (ht : t = a - (d + e) - 1) (ht0 : t < 0)
    (hd : 1 ≤ d) (he : 1 ≤ e) (ha : 0 ≤ a) (hpq : p ≤ q)
    (hx1 : 0 ≤ x1) (hxP : 0 ≤ xP) (hxQ : 0 ≤ xQ) (hy1 : 0 ≤ y1) (hyP : 0 ≤ yP) (hyQ : 0 ≤ yQ)
    (hu : a + p + q + (d + e) + 2 < 12)
    (hP : xP + yP = a + q + 1) (hQ : xQ + yQ = a + p + 1)
    (hX : x1 + xP + xQ = a + p + q + (d + e) + 2 - d)
    (hY : y1 + yP + yQ = a + p + q + (d + e) + 2 - e)
    (g0x : Gap t e 0) (g0y : Gap t d 0)
    (gqxP : Gap q e xP) (gqyP : Gap q d yP) (gpxQ : Gap p e xQ) (gpyQ : Gap p d yQ)
    (gqD : Gap q e (xP + xQ)) (gqE : Gap q d (yP + yQ))
    (gpD : Gap p e (xP + xQ)) (gpE : Gap p d (yP + yQ))
    (gpxP : Gap p e xP) (gpyP : Gap p d yP) (gpx1 : Gap p e x1) (gpy1 : Gap p d y1) :
    (x1 ≤ p ∧ yP + yQ ≤ p) ∨ (y1 ≤ p ∧ xP + xQ ≤ p) := by
  unfold Gap at *
  -- `S = ∅`: `a ≤ min(d, e) - 1`
  have had : a ≤ d - 1 := by rcases g0x with h | h <;> linarith
  have hae : a ≤ e - 1 := by rcases g0y with h | h <;> linarith
  -- column `P` atoms are `≤ q`, column `Q` atoms are `≤ p`
  have xPq : xP ≤ q := by rcases gqxP with h | h <;> linarith
  have yPq : yP ≤ q := by rcases gqyP with h | h <;> linarith
  have xQp : xQ ≤ p := by rcases gpxQ with h | h <;> linarith
  have yQp : yQ ≤ p := by rcases gpyQ with h | h <;> linarith
  have p1 : a + 1 ≤ p := by linarith
  -- `p ≥ 3`
  have p3 : 3 ≤ p := by
    by_contra hp; push Not at hp
    have Dq : xP + xQ ≤ q := by rcases gqD with h | h <;> linarith
    have Eq : yP + yQ ≤ q := by rcases gqE with h | h <;> linarith
    have Dp : p + e + 2 ≤ xP + xQ := by rcases gpD with h | h <;> linarith
    have Ep : p + d + 2 ≤ yP + yQ := by rcases gpE with h | h <;> linarith
    have xPb : p + e + 2 ≤ xP := by rcases gpxP with h | h <;> linarith
    have yPb : p + d + 2 ≤ yP := by rcases gpyP with h | h <;> linarith
    linarith
  by_cases hD : p < xP + xQ
  · left
    have Dp : p + e + 2 ≤ xP + xQ := by rcases gpD with h | h <;> linarith
    constructor
    · rcases gpx1 with h | h
      · exact h
      · exfalso; linarith
    · rcases gpE with h | h
      · exact h
      · exfalso; linarith
  · right
    push Not at hD
    have hE : p < yP + yQ := by linarith
    have Ep : p + d + 2 ≤ yP + yQ := by rcases gpE with h | h <;> linarith
    refine ⟨?_, hD⟩
    rcases gpy1 with h | h
    · exact h
    · exfalso; linarith

/-! ## One side (C, or R after transposition)

`c k`, `w k` are C's and U's values of atom `k` (row-major).  The output is
Lemma 2's `U({1, x_1}) < u` for both bottom rows, and (given the transposed
`U({1,2}), U({1,3}) < u` and `u < 12`) the row statement of the 2×2 table. -/
theorem oneSide (c0 c1 c2 c3 c4 c5 c6 c7 c8 w0 w1 w2 w3 w4 w5 w6 w7 w8 z : ℝ)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6) (hc7 : 0 ≤ c7) (hc8 : 0 ≤ c8)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hw5 : 0 ≤ w5) (hw6 : 0 ≤ w6) (hw7 : 0 ≤ w7) (hw8 : 0 ≤ w8)
    (col0 : c0 + c3 + c6 = z + 1) (col1 : c1 + c4 + c7 = z + 1) (col2 : c2 + c5 + c8 = z + 1)
    (row1 : c3 + c4 + c5 ≤ z) (row2 : c6 + c7 + c8 ≤ z)
    (hwt : w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 = 3 * z + 3)
    (hwr1 : w3 + w4 + w5 < z + 1) (hwr2 : w6 + w7 + w8 < z + 1)
    (hwc1 : w1 + w4 + w7 < z + 1) (hwc2 : w2 + w5 + w8 < z + 1)
    (hX : ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 c0 + sel m1 c1 + sel m2 c2 + sel m3 c3 + sel m4 c4 + sel m5 c5 ≤ z ∨
      sel (!m0) w0 + sel (!m1) w1 + sel (!m2) w2 + sel (!m3) w3 + sel (!m4) w4 +
        sel (!m5) w5 < z + 1)
    (hY : ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 c0 + sel m1 c1 + sel m2 c2 + sel m3 c6 + sel m4 c7 + sel m5 c8 ≤ z ∨
      sel (!m0) w0 + sel (!m1) w1 + sel (!m2) w2 + sel (!m3) w6 + sel (!m4) w7 +
        sel (!m5) w8 < z + 1) :
    (w0 + w3 < z + 1 ∧ w0 + w6 < z + 1) ∧
    (w0 + w1 < z + 1 → w0 + w2 < z + 1 → z < 11 →
      (w1 + w3 < z + 1 ∧ w2 + w3 < z + 1 ∧ ¬ w1 + w6 < z + 1 ∧ ¬ w2 + w6 < z + 1) ∨
      (w1 + w6 < z + 1 ∧ w2 + w6 < z + 1 ∧ ¬ w1 + w3 < z + 1 ∧ ¬ w2 + w3 < z + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = z + 1 - (c3 + c4 + c5) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = z + 1 - (c6 + c7 + c8) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = d + e := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t, t = c0 - s - 1 := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = c1 - s - 1 := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = c2 - s - 1 := ⟨_, rfl⟩
  obtain ⟨GX_0_e, GX_0_0, GX_0_1, GX_0_2, GX_0_01, GX_0_02, GX_0_12, GX_1_e, GX_1_0, GX_1_1, GX_1_2, GX_1_01, GX_1_02, GX_1_12, GX_2_e, GX_2_0, GX_2_1, GX_2_2, GX_2_01, GX_2_02, GX_2_12, GXu0, GXL0, GXL1, GXL2, GXT1, GXT2, GXO1, GXO2, GXO3, GXO4⟩ :=
    rowFacts c0 c1 c2 c3 c4 c5 c6 c7 c8 w0 w1 w2 w3 w4 w5 w6 w7 w8 z s e t0 t1 t2
      hc6 hc7 hc8 hw0 hw7 hw8 col0 col1 col2 row2 hwt hwr2 hwc1 hwc2 hX
      (by rw [hs, hd, he]) he ht0 ht1 ht2
  obtain ⟨GY_0_e, GY_0_0, GY_0_1, GY_0_2, GY_0_01, GY_0_02, GY_0_12, GY_1_e, GY_1_0, GY_1_1, GY_1_2, GY_1_01, GY_1_02, GY_1_12, GY_2_e, GY_2_0, GY_2_1, GY_2_2, GY_2_01, GY_2_02, GY_2_12, GYu0, GYL0, GYL1, GYL2, GYT1, GYT2, GYO1, GYO2, GYO3, GYO4⟩ :=
    rowFacts c0 c1 c2 c6 c7 c8 c3 c4 c5 w0 w1 w2 w6 w7 w8 w3 w4 w5 z s d t0 t1 t2
      hc3 hc4 hc5 hw0 hw4 hw5 (by linarith) (by linarith) (by linarith) row1 (by linarith) hwr1
      (by linarith) (by linarith) hY (by rw [hs, hd, he]; ring) hd ht0 ht1 ht2
  refine ⟨⟨GXu0, GYu0⟩, ?_⟩
  intro h01 h02 hz
  have hd1 : 1 ≤ d := by linarith
  have he1 : 1 ≤ e := by linarith
  have T1 := GXT1 h01
  have T2 := GXT2 h02
  have t1n : 0 ≤ t1 := by linarith
  have t2n : 0 ≤ t2 := by linarith
  have x0g : 1 ≤ c3 := by linarith
  have x1g : 1 ≤ c4 := by linarith
  have x2g : 1 ≤ c5 := by linarith
  have y0g : 1 ≤ c6 := by linarith
  have y1g : 1 ≤ c7 := by linarith
  have y2g : 1 ≤ c8 := by linarith
  by_cases ht0n : 0 ≤ t0
  · exfalso
    rcases le_total t0 t1 with h01 | h01 <;> rcases le_total t1 t2 with h12 | h12 <;>
      rcases le_total t0 t2 with h02 | h02
    · exact case1_core t0 t1 t2 d e c3 c4 c5 c6 c7 c8 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x0g x1g x2g y0g y1g y2g (by linarith) (by linarith) (by linarith) GX_0_0 GX_0_1 GX_0_2 GX_0_01 GX_0_02 GX_0_12 GY_0_0 GY_0_1 GY_0_2 GY_0_01 GY_0_02 GY_0_12 GX_1_2 GY_1_2
    · exact case1_core t0 t1 t2 d e c3 c4 c5 c6 c7 c8 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x0g x1g x2g y0g y1g y2g (by linarith) (by linarith) (by linarith) GX_0_0 GX_0_1 GX_0_2 GX_0_01 GX_0_02 GX_0_12 GY_0_0 GY_0_1 GY_0_2 GY_0_01 GY_0_02 GY_0_12 GX_1_2 GY_1_2
    · exact case1_core t0 t2 t1 d e c3 c5 c4 c6 c8 c7 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x0g x2g x1g y0g y2g y1g (by linarith) (by linarith) (by linarith) GX_0_0 GX_0_2 GX_0_1 GX_0_02 GX_0_01 (Gap.comm GX_0_12) GY_0_0 GY_0_2 GY_0_1 GY_0_02 GY_0_01 (Gap.comm GY_0_12) GX_2_1 GY_2_1
    · exact case1_core t2 t0 t1 d e c5 c3 c4 c8 c6 c7 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x2g x0g x1g y2g y0g y1g (by linarith) (by linarith) (by linarith) GX_2_2 GX_2_0 GX_2_1 (Gap.comm GX_2_02) (Gap.comm GX_2_12) GX_2_01 GY_2_2 GY_2_0 GY_2_1 (Gap.comm GY_2_02) (Gap.comm GY_2_12) GY_2_01 GX_0_1 GY_0_1
    · exact case1_core t1 t0 t2 d e c4 c3 c5 c7 c6 c8 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x1g x0g x2g y1g y0g y2g (by linarith) (by linarith) (by linarith) GX_1_1 GX_1_0 GX_1_2 (Gap.comm GX_1_01) GX_1_12 GX_1_02 GY_1_1 GY_1_0 GY_1_2 (Gap.comm GY_1_01) GY_1_12 GY_1_02 GX_0_2 GY_0_2
    · exact case1_core t1 t2 t0 d e c4 c5 c3 c7 c8 c6 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x1g x2g x0g y1g y2g y0g (by linarith) (by linarith) (by linarith) GX_1_1 GX_1_2 GX_1_0 GX_1_12 (Gap.comm GX_1_01) (Gap.comm GX_1_02) GY_1_1 GY_1_2 GY_1_0 GY_1_12 (Gap.comm GY_1_01) (Gap.comm GY_1_02) GX_2_0 GY_2_0
    · exact case1_core t2 t1 t0 d e c5 c4 c3 c8 c7 c6 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x2g x1g x0g y2g y1g y0g (by linarith) (by linarith) (by linarith) GX_2_2 GX_2_1 GX_2_0 (Gap.comm GX_2_12) (Gap.comm GX_2_02) (Gap.comm GX_2_01) GY_2_2 GY_2_1 GY_2_0 (Gap.comm GY_2_12) (Gap.comm GY_2_02) (Gap.comm GY_2_01) GX_1_0 GY_1_0
    · exact case1_core t2 t1 t0 d e c5 c4 c3 c8 c7 c6 hd1 he1 (by linarith) (by linarith) (by linarith) (by linarith) x2g x1g x0g y2g y1g y0g (by linarith) (by linarith) (by linarith) GX_2_2 GX_2_1 GX_2_0 (Gap.comm GX_2_12) (Gap.comm GX_2_02) (Gap.comm GX_2_01) GY_2_2 GY_2_1 GY_2_0 (Gap.comm GY_2_12) (Gap.comm GY_2_02) (Gap.comm GY_2_01) GX_1_0 GY_1_0
  · push Not at ht0n
    rcases le_total t1 t2 with hpq | hpq
    · rcases case2_core t0 c0 t1 t2 d e c3 c4 c5 c6 c7 c8 (by rw [ht0, hs]) ht0n hd1 he1 hc0 hpq
        hc3 hc4 hc5 hc6 hc7 hc8 (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) GX_0_e GY_0_e GX_2_1 GY_2_1 GX_1_2 GY_1_2 GX_2_12 GY_2_12 GX_1_12 GY_1_12
        GX_1_1 GY_1_1 GX_1_0 GY_1_0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨GXO1 (by linarith), GXO2 (by linarith), GYO3 (by linarith), GYO4 (by linarith)⟩
      · right
        exact ⟨GYO1 (by linarith), GYO2 (by linarith), GXO3 (by linarith), GXO4 (by linarith)⟩
    · rcases case2_core t0 c0 t2 t1 d e c3 c5 c4 c6 c8 c7 (by rw [ht0, hs]) ht0n hd1 he1 hc0 hpq
        hc3 hc5 hc4 hc6 hc8 hc7 (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) GX_0_e GY_0_e GX_1_2 GY_1_2 GX_2_1 GY_2_1 (Gap.comm GX_1_12)
        (Gap.comm GY_1_12) (Gap.comm GX_2_12) (Gap.comm GY_2_12)
        GX_2_2 GY_2_2 GX_2_0 GY_2_0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨GXO1 (by linarith), GXO2 (by linarith), GYO3 (by linarith), GYO4 (by linarith)⟩
      · right
        exact ⟨GYO1 (by linarith), GYO2 (by linarith), GXO3 (by linarith), GXO4 (by linarith)⟩

/-! ## The model: 9 atoms, rows, columns, the 192 allocations of FN §3.4 -/

theorem sum9 (g : Fin 9 → ℝ) :
    ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero, add_assoc]
  rfl

theorem value_items (f : Fin 9 → ℝ) (q : Allocation (Fin 9)) (j : Fin 3) :
    value f (items q j) = ∑ k, if q k = j then f k else 0 := by
  simp [value, items, Finset.sum_filter]

theorem value_rowB (f : Fin 9 → ℝ) :
    value f (rowB 0) = f 0 + f 1 + f 2 ∧ value f (rowB 1) = f 3 + f 4 + f 5 ∧
    value f (rowB 2) = f 6 + f 7 + f 8 := by
  simp only [value, rowB, Finset.sum_filter, sum9]
  refine ⟨?_, ?_, ?_⟩ <;> simp

theorem value_colB (f : Fin 9 → ℝ) :
    value f (colB 0) = f 0 + f 3 + f 6 ∧ value f (colB 1) = f 1 + f 4 + f 7 ∧
    value f (colB 2) = f 2 + f 5 + f 8 := by
  simp only [value, colB, Finset.sum_filter, sum9]
  refine ⟨?_, ?_, ?_⟩ <;> simp

theorem value_univ (f : Fin 9 → ℝ) :
    value f Finset.univ = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := sum9 f

/-- FN §3.4, allocation types 1–2: R gets `r_2` or `r_3`, and C and U split the
remaining six atoms so that each gets one or two atoms of `r_1` (96 allocations). -/
def RowSplit (q : Allocation (Fin 9)) : Prop :=
  ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ items q 0 = rowB r ∧
    (∃ k ∈ rowB 0, q k = 1) ∧ (∃ k ∈ rowB 0, q k = 2)

/-- FN §3.4, allocation types 3–4: C gets `c_2` or `c_3`, and R and U split the
remaining six atoms so that each gets one or two atoms of `c_1` (96 allocations). -/
def ColSplit (q : Allocation (Fin 9)) : Prop :=
  ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ items q 1 = colB c ∧
    (∃ k ∈ colB 0, q k = 0) ∧ (∃ k ∈ colB 0, q k = 2)

/-- The 192 allocations of MILP9g/MILP9G (FN §3.4). -/
def FNAlloc (q : Allocation (Fin 9)) : Prop := RowSplit q ∨ ColSplit q

/-- Owner of a selected atom on the C side (`C`, else `U`). -/
def tC (b : Bool) : Fin 3 := if b then 1 else 2
/-- Owner of a selected atom on the R side (`R`, else `U`). -/
def tR (b : Bool) : Fin 3 := if b then 0 else 2

@[simp] theorem tC_0 (b : Bool) : (tC b = 0) ↔ False := by cases b <;> decide
@[simp] theorem tC_1 (b : Bool) : (tC b = 1) ↔ b = true := by cases b <;> decide
@[simp] theorem tC_2 (b : Bool) : (tC b = 2) ↔ b = false := by cases b <;> decide
@[simp] theorem tR_0 (b : Bool) : (tR b = 0) ↔ b = true := by cases b <;> decide
@[simp] theorem tR_1 (b : Bool) : (tR b = 1) ↔ False := by cases b <;> decide
@[simp] theorem tR_2 (b : Bool) : (tR b = 2) ↔ b = false := by cases b <;> decide

theorem or3 {m0 m1 m2 : Bool} (h : (m0 || m1 || m2) = true) :
    m0 = true ∨ m1 = true ∨ m2 = true := by
  cases m0 <;> cases m1 <;> cases m2 <;> simp_all

theorem and3 {m0 m1 m2 : Bool} (h : (m0 && m1 && m2) = false) :
    m0 = false ∨ m1 = false ∨ m2 = false := by
  cases m0 <;> cases m1 <;> cases m2 <;> simp_all

/-! ## (H) restricted to the splits used by Lemma 1 -/

theorem hallCX (v : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hall : ∀ q : Allocation (Fin 9), FNAlloc q → value (v 0) (items q 0) ≤ z ∨
      value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1)
    (hO : v 0 6 + v 0 7 + v 0 8 = z + 1) :
    ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 (v 1 0) + sel m1 (v 1 1) + sel m2 (v 1 2) + sel m3 (v 1 3) + sel m4 (v 1 4) + sel m5 (v 1 5) ≤ z ∨
      sel (!m0) (v 2 0) + sel (!m1) (v 2 1) + sel (!m2) (v 2 2) + sel (!m3) (v 2 3) + sel (!m4) (v 2 4) + sel (!m5) (v 2 5) < z + 1 := by
  intro m0 m1 m2 m3 m4 m5 h1 h2
  have hq : FNAlloc ![tC m0, tC m1, tC m2, tC m3, tC m4, tC m5, 0, 0, 0] := by
    refine Or.inl ⟨2, by norm_num, ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [rowB]
    · rcases or3 h1 with h | h | h
      · exact ⟨0, by simp [rowB], by simp [h]⟩
      · exact ⟨1, by simp [rowB], by simp [h]⟩
      · exact ⟨2, by simp [rowB], by simp [h]⟩
    · rcases and3 h2 with h | h | h
      · exact ⟨0, by simp [rowB], by simp [h]⟩
      · exact ⟨1, by simp [rowB], by simp [h]⟩
      · exact ⟨2, by simp [rowB], by simp [h]⟩
  rcases hall _ hq with h | h | h <;> rw [value_items, sum9] at h

  · exfalso; simp at h; linarith
  · left; simp [sel] at h ⊢; linarith
  · right; simp [sel] at h ⊢; linarith

theorem hallCY (v : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hall : ∀ q : Allocation (Fin 9), FNAlloc q → value (v 0) (items q 0) ≤ z ∨
      value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1)
    (hO : v 0 3 + v 0 4 + v 0 5 = z + 1) :
    ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 (v 1 0) + sel m1 (v 1 1) + sel m2 (v 1 2) + sel m3 (v 1 6) + sel m4 (v 1 7) + sel m5 (v 1 8) ≤ z ∨
      sel (!m0) (v 2 0) + sel (!m1) (v 2 1) + sel (!m2) (v 2 2) + sel (!m3) (v 2 6) + sel (!m4) (v 2 7) + sel (!m5) (v 2 8) < z + 1 := by
  intro m0 m1 m2 m3 m4 m5 h1 h2
  have hq : FNAlloc ![tC m0, tC m1, tC m2, 0, 0, 0, tC m3, tC m4, tC m5] := by
    refine Or.inl ⟨1, by norm_num, ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [rowB]
    · rcases or3 h1 with h | h | h
      · exact ⟨0, by simp [rowB], by simp [h]⟩
      · exact ⟨1, by simp [rowB], by simp [h]⟩
      · exact ⟨2, by simp [rowB], by simp [h]⟩
    · rcases and3 h2 with h | h | h
      · exact ⟨0, by simp [rowB], by simp [h]⟩
      · exact ⟨1, by simp [rowB], by simp [h]⟩
      · exact ⟨2, by simp [rowB], by simp [h]⟩
  rcases hall _ hq with h | h | h <;> rw [value_items, sum9] at h

  · exfalso; simp at h; linarith
  · left; simp [sel] at h ⊢; linarith
  · right; simp [sel] at h ⊢; linarith

theorem hallRX (v : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hall : ∀ q : Allocation (Fin 9), FNAlloc q → value (v 0) (items q 0) ≤ z ∨
      value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1)
    (hO : v 1 2 + v 1 5 + v 1 8 = z + 1) :
    ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 (v 0 0) + sel m1 (v 0 3) + sel m2 (v 0 6) + sel m3 (v 0 1) + sel m4 (v 0 4) + sel m5 (v 0 7) ≤ z ∨
      sel (!m0) (v 2 0) + sel (!m1) (v 2 3) + sel (!m2) (v 2 6) + sel (!m3) (v 2 1) + sel (!m4) (v 2 4) + sel (!m5) (v 2 7) < z + 1 := by
  intro m0 m1 m2 m3 m4 m5 h1 h2
  have hq : FNAlloc ![tR m0, tR m3, 1, tR m1, tR m4, 1, tR m2, tR m5, 1] := by
    refine Or.inr ⟨2, by norm_num, ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [colB]
    · rcases or3 h1 with h | h | h
      · exact ⟨0, by simp [colB], by simp [h]⟩
      · exact ⟨3, by simp [colB], by simp [h]⟩
      · exact ⟨6, by simp [colB], by simp [h]⟩
    · rcases and3 h2 with h | h | h
      · exact ⟨0, by simp [colB], by simp [h]⟩
      · exact ⟨3, by simp [colB], by simp [h]⟩
      · exact ⟨6, by simp [colB], by simp [h]⟩
  rcases hall _ hq with h | h | h <;> rw [value_items, sum9] at h

  · left; simp [sel] at h ⊢; linarith
  · exfalso; simp at h; linarith
  · right; simp [sel] at h ⊢; linarith

theorem hallRY (v : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hall : ∀ q : Allocation (Fin 9), FNAlloc q → value (v 0) (items q 0) ≤ z ∨
      value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1)
    (hO : v 1 1 + v 1 4 + v 1 7 = z + 1) :
    ∀ m0 m1 m2 m3 m4 m5 : Bool, (m0 || m1 || m2) = true → (m0 && m1 && m2) = false →
      sel m0 (v 0 0) + sel m1 (v 0 3) + sel m2 (v 0 6) + sel m3 (v 0 2) + sel m4 (v 0 5) + sel m5 (v 0 8) ≤ z ∨
      sel (!m0) (v 2 0) + sel (!m1) (v 2 3) + sel (!m2) (v 2 6) + sel (!m3) (v 2 2) + sel (!m4) (v 2 5) + sel (!m5) (v 2 8) < z + 1 := by
  intro m0 m1 m2 m3 m4 m5 h1 h2
  have hq : FNAlloc ![tR m0, 1, tR m3, tR m1, 1, tR m4, tR m2, 1, tR m5] := by
    refine Or.inr ⟨1, by norm_num, ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp [colB]
    · rcases or3 h1 with h | h | h
      · exact ⟨0, by simp [colB], by simp [h]⟩
      · exact ⟨3, by simp [colB], by simp [h]⟩
      · exact ⟨6, by simp [colB], by simp [h]⟩
    · rcases and3 h2 with h | h | h
      · exact ⟨0, by simp [colB], by simp [h]⟩
      · exact ⟨3, by simp [colB], by simp [h]⟩
      · exact ⟨6, by simp [colB], by simp [h]⟩
  rcases hall _ hq with h | h | h <;> rw [value_items, sum9] at h

  · left; simp [sel] at h ⊢; linarith
  · exfalso; simp at h; linarith
  · right; simp [sel] at h ⊢; linarith

/-! ## Main theorem -/

/-- **Theorem 1 of the note: MILP9g, strict form, from the 192 allocations.**
Nine atoms in row-major order, agents `0 = R`, `1 = C`, `2 = U`, `u = z + 1`.
Hypotheses: non-negativity (`hv`); `z ≥ 0` (`hz`, not used by the proof); (B1) `hR`, `hC`,
`hUt`; (B2) `hRc`, `hCr`; (B3) `hU`; (H) `hall`, only for the 192 allocations `FNAlloc`
of Feige–Norkin §3.4.  Conclusion `z ≥ 11`, i.e. `u ≥ 12`. -/
theorem fn_milp9g_short192 (v : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hv : ∀ a i, 0 ≤ v a i) (hz : 0 ≤ z)
    (hR : ∀ r < 3, value (v 0) (rowB r) = z + 1)
    (hC : ∀ c < 3, value (v 1) (colB c) = z + 1)
    (hRc : value (v 0) (colB 1) ≤ z ∧ value (v 0) (colB 2) ≤ z)
    (hCr : value (v 1) (rowB 1) ≤ z ∧ value (v 1) (rowB 2) ≤ z)
    (hU : value (v 2) (rowB 1) < z + 1 ∧ value (v 2) (rowB 2) < z + 1 ∧
      value (v 2) (colB 1) < z + 1 ∧ value (v 2) (colB 2) < z + 1)
    (hUt : value (v 2) Finset.univ = 3 * z + 3)
    (hall : ∀ q : Allocation (Fin 9), FNAlloc q → value (v 0) (items q 0) ≤ z ∨
      value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1) :
    11 ≤ z := by
  by_contra hlt
  push Not at hlt
  have R0 := hR 0 (by norm_num)
  have R1 := hR 1 (by norm_num)
  have R2 := hR 2 (by norm_num)
  have C0 := hC 0 (by norm_num)
  have C1 := hC 1 (by norm_num)
  have C2 := hC 2 (by norm_num)
  obtain ⟨Rc1, Rc2⟩ := hRc
  obtain ⟨Cr1, Cr2⟩ := hCr
  obtain ⟨Ur1, Ur2, Uc1, Uc2⟩ := hU
  rw [(value_rowB _).1] at R0
  rw [(value_rowB _).2.1] at R1 Cr1 Ur1
  rw [(value_rowB _).2.2] at R2 Cr2 Ur2
  rw [(value_colB _).1] at C0
  rw [(value_colB _).2.1] at C1 Rc1 Uc1
  rw [(value_colB _).2.2] at C2 Rc2 Uc2
  rw [value_univ] at hUt
  obtain ⟨⟨C03, C06⟩, Cmain⟩ :=
    oneSide (v 1 0) (v 1 1) (v 1 2) (v 1 3) (v 1 4) (v 1 5) (v 1 6) (v 1 7) (v 1 8)
      (v 2 0) (v 2 1) (v 2 2) (v 2 3) (v 2 4) (v 2 5) (v 2 6) (v 2 7) (v 2 8) z
      (hv 1 0) (hv 1 1) (hv 1 2) (hv 1 3) (hv 1 4) (hv 1 5) (hv 1 6) (hv 1 7) (hv 1 8)
      (hv 2 0) (hv 2 1) (hv 2 2) (hv 2 3) (hv 2 4) (hv 2 5) (hv 2 6) (hv 2 7) (hv 2 8)
      C0 C1 C2 Cr1 Cr2 hUt Ur1 Ur2 Uc1 Uc2 (hallCX v z hall R2) (hallCY v z hall R1)
  obtain ⟨⟨R03, R06⟩, Rmain⟩ :=
    oneSide (v 0 0) (v 0 3) (v 0 6) (v 0 1) (v 0 4) (v 0 7) (v 0 2) (v 0 5) (v 0 8)
      (v 2 0) (v 2 3) (v 2 6) (v 2 1) (v 2 4) (v 2 7) (v 2 2) (v 2 5) (v 2 8) z
      (hv 0 0) (hv 0 3) (hv 0 6) (hv 0 1) (hv 0 4) (hv 0 7) (hv 0 2) (hv 0 5) (hv 0 8)
      (hv 2 0) (hv 2 3) (hv 2 6) (hv 2 1) (hv 2 4) (hv 2 7) (hv 2 2) (hv 2 5) (hv 2 8)
      (by linarith) (by linarith) (by linarith) Rc1 Rc2 (by linarith) Uc1 Uc2 Ur1 Ur2
      (hallRX v z hall C2) (hallRY v z hall C1)
  -- the 2×2 table `[[{2,4},{3,4}],[{2,7},{3,7}]]` (paper's atoms): C fixes a row, R a column
  rcases Cmain R03 R06 hlt with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases Rmain C03 C06 hlt with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;> linarith

/-- **MILP9g, strict form, with (H) for all `3⁹` allocations** (a corollary of
`fn_milp9g_short192`): same hypotheses (B1)–(B3), conclusion `z ≥ 11`. -/
theorem fn_milp9g_short (v : Fin 3 → Fin 9 → ℝ) (z : ℝ)
    (hv : ∀ a i, 0 ≤ v a i) (hz : 0 ≤ z)
    (hR : ∀ r < 3, value (v 0) (rowB r) = z + 1)
    (hC : ∀ c < 3, value (v 1) (colB c) = z + 1)
    (hRc : value (v 0) (colB 1) ≤ z ∧ value (v 0) (colB 2) ≤ z)
    (hCr : value (v 1) (rowB 1) ≤ z ∧ value (v 1) (rowB 2) ≤ z)
    (hU : value (v 2) (rowB 1) < z + 1 ∧ value (v 2) (rowB 2) < z + 1 ∧
      value (v 2) (colB 1) < z + 1 ∧ value (v 2) (colB 2) < z + 1)
    (hUt : value (v 2) Finset.univ = 3 * z + 3)
    (hall : ∀ q : Allocation (Fin 9), value (v 0) (items q 0) ≤ z ∨
      value (v 1) (items q 1) ≤ z ∨ value (v 2) (items q 2) < z + 1) :
    11 ≤ z :=
  fn_milp9g_short192 v z hv hz hR hC hRc hCr hU hUt (fun q _ => hall q)

end FairDivision.Alpha3.FNShort
