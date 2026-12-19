import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic

/-!
# 21/22 for three agents: the numerical lemma (Lemma 3) and the row-0 dichotomy

Variables: one owner's 3×3 grid after the substitution `p_i = x_i - (3 + u + v)`
(rows `i = 0, 1, 2`; `y`, `z` are the two columns the owner rejects, with deficits
`u`, `v`; the note writes `u₁`, `u₂`).  Hypotheses (1)–(5) of the grid facts in
Section 5 of the note:
* (1) `p_i > 0`, `u, v > 0`, `y_i, z_i > 1`;
* (2) `q = p0 + p1 + p2 + 6 + 2u + 2v`; column sums `Σ y = q - u`, `Σ z = q - v`;
* (3) `y_i + z_i = p_j + p_k + 4 + u + v`;
* (4) for every nonempty set `T` of row indices, `Y = Σ_{ℓ ∈ T} y_ℓ` satisfies `Y < p_i` or
  `p_i + 3 + v < Y` (the seven sums are listed explicitly, so equal cell values are not
  merged); (5) the same for `z` with `u`.

* `lemma3_core`: the hand proof of Lemma 3 in the note, for the order `p1 < p2`, with only
  the 20 gap alternatives it uses.  Notation: the middle row has cells `a = y0`, `b = z0`;
  `P = p0`, `A = p1`, `B = p2`; rows `j`, `k` have cells `yj, zj` and `s, t` (the note
  writes `m = y2`, `n = z2`).  The case splits follow the note: Case I (`s < min(P, A)`),
  its column mirror I', Case II.1 (`A > P + 4 + u + v`), Case II.2.a, II.2.b and its mirror;
  every leaf is closed by `linarith`.
* `lemma3a` / `lemma3b`: if row 0 is middle (`p1 < y0, z0 < p2`, resp.
  `p2 < y0, z0 < p1`) then `q > 21`; both are instances of `lemma3_core` (for `lemma3b`,
  rows 1 and 2 exchanged).
* `rowSmall`: if `q ≤ 21`, one of `y0`, `z0` is below both `p1` and `p2` (Lemma 4).

The statements and proofs were written with AI assistance; their review status is
stated in the section "Status and use of AI" of the note (`paper/mms3-21-22.tex`).
-/

namespace FairDivision.Alpha3.R2122

set_option linter.unusedVariables false in
/-- Lemma 3 for the order `p1 < p2` (the hand proof of the note), with only the 20 gap
alternatives it uses.  Some hypotheses
(hB, ha, hyj, hb, hzj, sz, m1) are not needed; they are kept so that the
hypotheses are exactly the grid facts. -/
theorem lemma3_core {P A B u v a yj s b zj t q : ℝ}
    (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (ha : 1 < a) (hyj : 1 < yj) (hs : 1 < s) (hb : 1 < b) (hzj : 1 < zj) (ht : 1 < t)
    (hq : q = P + A + B + 6 + 2 * u + 2 * v)
    (ei : a + b = A + B + 4 + u + v) (ej : yj + zj = P + B + 4 + u + v)
    (ek : s + t = P + A + 4 + u + v)
    (sy : a + yj + s = q - u) (sz : b + zj + t = q - v)
    (m1 : A < a) (m2 : a < B) (m3 : A < b) (m4 : b < B)
    -- y column (gap v)
    (gsP : s < P ∨ P + 3 + v < s) (gsA : s < A ∨ A + 3 + v < s) (gsB : s < B ∨ B + 3 + v < s)
    (gyjP : yj < P ∨ P + 3 + v < yj) (gyjA : yj < A ∨ A + 3 + v < yj)
    (gyjB : yj < B ∨ B + 3 + v < yj) (gaP : a < P ∨ P + 3 + v < a)
    (gasP : a + s < P ∨ P + 3 + v < a + s) (gasB : a + s < B ∨ B + 3 + v < a + s)
    (gyjsB : yj + s < B ∨ B + 3 + v < yj + s)
    -- z column (gap u)
    (gtP : t < P ∨ P + 3 + u < t) (gtA : t < A ∨ A + 3 + u < t) (gtB : t < B ∨ B + 3 + u < t)
    (gzjP : zj < P ∨ P + 3 + u < zj) (gzjA : zj < A ∨ A + 3 + u < zj)
    (gzjB : zj < B ∨ B + 3 + u < zj) (gbP : b < P ∨ P + 3 + u < b)
    (gbtP : b + t < P ∨ P + 3 + u < b + t) (gbtB : b + t < B ∨ B + 3 + u < b + t)
    (gzjtB : zj + t < B ∨ B + 3 + u < zj + t) :
    21 < q := by
  by_contra hq21
  rw [not_lt] at hq21
  -- Case I: s < min(P, A)
  by_cases hI : s < P ∧ s < A
  · obtain ⟨hsP, hsA⟩ := hI
    by_cases hs3 : 3 < s
    · rcases gyjB with h1 | h1
      · linarith
      · rcases gzjP with h2 | h2 <;> linarith
    · rw [not_lt] at hs3
      rcases gasB with hC | hC
      · rcases gyjB with h1 | h1
        · -- I.1
          rcases gyjsB with hB1 | hB1 <;> rcases gzjtB with hB2 | hB2 <;>
            rcases gbtB with hC2 | hC2 <;> linarith
        · -- I.2
          rcases gzjP with h2 | h2
          · have hPb : a - A - 4 - u - v + 5 < P + (b - A - 4 - u - v) := by
              rcases gtB with h3 | h3 <;> linarith
            by_cases hAa : 7 + u + v ≤ a
            · linarith
            · rcases gzjA with h4 | h4 <;> rcases gaP with h5 | h5 <;>
                rcases gasP with h6 | h6 <;> linarith
          · linarith
      · linarith
  -- Case I': t < min(P, A) (mirror: exchange the two columns)
  by_cases hI' : t < P ∧ t < A
  · obtain ⟨htP, htA⟩ := hI'
    by_cases ht3 : 3 < t
    · rcases gzjB with h1 | h1
      · linarith
      · rcases gyjP with h2 | h2 <;> linarith
    · rw [not_lt] at ht3
      rcases gbtB with hC | hC
      · rcases gzjB with h1 | h1
        · rcases gzjtB with hB1 | hB1 <;> rcases gyjsB with hB2 | hB2 <;>
            rcases gasB with hC2 | hC2 <;> linarith
        · rcases gyjP with h2 | h2
          · have hPb : b - A - 4 - u - v + 5 < P + (a - A - 4 - u - v) := by
              rcases gsB with h3 | h3 <;> linarith
            by_cases hAb : 7 + u + v ≤ b
            · linarith
            · rcases gyjA with h4 | h4 <;> rcases gbP with h5 | h5 <;>
                rcases gbtP with h6 | h6 <;> linarith
          · linarith
      · linarith
  -- Case II: neither s nor t is below min(P, A)
  rcases le_or_gt P A with hPA | hPA
  · -- min = P: Case II.1 (A > P + 4 + u + v)
    have hsL : P + 3 + v < s := by
      rcases gsP with h | h
      · exact absurd ⟨h, by linarith⟩ hI
      · exact h
    have htL : P + 3 + u < t := by
      rcases gtP with h | h
      · exact absurd ⟨h, by linarith⟩ hI'
      · exact h
    rcases gsA with h1 | h1
    · rcases gtA with h2 | h2
      · by_cases hP1 : 1 ≤ P
        · linarith
        · rcases gyjsB with h3 | h3 <;> rcases gzjtB with h4 | h4 <;> linarith
      · linarith
    · linarith
  · -- min = A: Case II.2 (P > A + 4 + u + v)
    have hsL : A + 3 + v < s := by
      rcases gsA with h | h
      · exact absurd ⟨by linarith, h⟩ hI
      · exact h
    have htL : A + 3 + u < t := by
      rcases gtA with h | h
      · exact absurd ⟨by linarith, h⟩ hI'
      · exact h
    rcases gsP with h1 | h1
    · rcases gtP with h2 | h2
      · rcases gyjB with d1 | d1
        · -- II.2.b: alpha > J + 2 + v
          by_cases hA1 : 1 < A
          · rcases gzjB with e | e
            · linarith
            · rcases gyjP with e' | e' <;> linarith
          · rcases gbtB with c2 | c2
            · rcases gzjB with e | e
              · rcases gasB with c1 | c1 <;> linarith
              · rcases gyjP with e' | e'
                · rcases gaP with f | f <;> linarith
                · linarith
            · linarith
        · rcases gzjP with d1' | d1'
          · rcases gzjB with d2 | d2
            · -- mirror of II.2.b: beta > I + 2 + u, alpha < J - 2 - u
              by_cases hA1 : 1 < A
              · linarith
              · rcases gasB with c1 | c1
                · rcases gbP with f | f <;> linarith
                · linarith
            · rcases gyjP with d2' | d2'
              · -- II.2.a
                rcases gsB with h3 | h3 <;> rcases gtB with h4 | h4 <;>
                  rcases gasP with h5 | h5 <;> linarith
              · linarith
          · linarith
      · linarith
    · linarith

theorem lemma3a {p0 p1 p2 u v y0 y1 y2 z0 z1 z2 q : ℝ}
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) (hu : 0 < u) (hv : 0 < v)
    (hy0 : 1 < y0) (hy1 : 1 < y1) (hy2 : 1 < y2)
    (hz0 : 1 < z0) (hz1 : 1 < z1) (hz2 : 1 < z2)
    (hq : q = p0 + p1 + p2 + 6 + 2 * u + 2 * v)
    (e0 : y0 + z0 = p1 + p2 + 4 + u + v) (e1 : y1 + z1 = p0 + p2 + 4 + u + v)
    (e2 : y2 + z2 = p0 + p1 + 4 + u + v)
    (sy : y0 + y1 + y2 = q - u) (sz : z0 + z1 + z2 = q - v)
    (gy0 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p0 ∨ p0 + 3 + v < Y)
    (gy1 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p1 ∨ p1 + 3 + v < Y)
    (gy2 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p2 ∨ p2 + 3 + v < Y)
    (gz0 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p0 ∨ p0 + 3 + u < Z)
    (gz1 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p1 ∨ p1 + 3 + u < Z)
    (gz2 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p2 ∨ p2 + 3 + u < Z)
    (m1 : p1 < y0) (m2 : y0 < p2) (m3 : p1 < z0) (m4 : z0 < p2) : 21 < q :=
  lemma3_core (P := p0) (A := p1) (B := p2) (a := y0) (yj := y1) (s := y2) (b := z0) (zj := z1)
    (t := z2) hp0 hp1 hp2 hu hv hy0 hy1 hy2 hz0 hz1 hz2 hq e0 e1 e2 sy sz m1 m2 m3 m4
    (gy0 _ (by simp)) (gy1 _ (by simp)) (gy2 _ (by simp))
    (gy0 _ (by simp)) (gy1 _ (by simp)) (gy2 _ (by simp)) (gy0 _ (by simp))
    (gy0 (y0 + y2) (by simp)) (gy2 (y0 + y2) (by simp)) (gy2 (y1 + y2) (by simp))
    (gz0 _ (by simp)) (gz1 _ (by simp)) (gz2 _ (by simp))
    (gz0 _ (by simp)) (gz1 _ (by simp)) (gz2 _ (by simp)) (gz0 _ (by simp))
    (gz0 (z0 + z2) (by simp)) (gz2 (z0 + z2) (by simp)) (gz2 (z1 + z2) (by simp))

set_option linter.unusedVariables false in
theorem lemma3b {p0 p1 p2 u v y0 y1 y2 z0 z1 z2 q : ℝ}
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) (hu : 0 < u) (hv : 0 < v)
    (hy0 : 1 < y0) (hy1 : 1 < y1) (hy2 : 1 < y2)
    (hz0 : 1 < z0) (hz1 : 1 < z1) (hz2 : 1 < z2)
    (hq : q = p0 + p1 + p2 + 6 + 2 * u + 2 * v)
    (e0 : y0 + z0 = p1 + p2 + 4 + u + v) (e1 : y1 + z1 = p0 + p2 + 4 + u + v)
    (e2 : y2 + z2 = p0 + p1 + 4 + u + v)
    (sy : y0 + y1 + y2 = q - u) (sz : z0 + z1 + z2 = q - v)
    (gy0 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p0 ∨ p0 + 3 + v < Y)
    (gy1 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p1 ∨ p1 + 3 + v < Y)
    (gy2 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p2 ∨ p2 + 3 + v < Y)
    (gz0 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p0 ∨ p0 + 3 + u < Z)
    (gz1 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p1 ∨ p1 + 3 + u < Z)
    (gz2 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p2 ∨ p2 + 3 + u < Z)
    (m1 : p2 < y0) (m2 : y0 < p1) (m3 : p2 < z0) (m4 : z0 < p1) : 21 < q := by
  have gyjsB := gy1 (y1 + y2) (by simp)
  have gzjtB := gz1 (z1 + z2) (by simp)
  rw [add_comm y1 y2] at gyjsB
  rw [add_comm z1 z2] at gzjtB
  exact lemma3_core (P := p0) (A := p2) (B := p1) (a := y0) (yj := y2) (s := y1) (b := z0) (zj := z2)
    (t := z1) (q := q) hp0 hp2 hp1 hu hv hy0 hy2 hy1 hz0 hz2 hz1 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) m1 m2 m3 m4
    (gy0 _ (by simp)) (gy2 _ (by simp)) (gy1 _ (by simp))
    (gy0 _ (by simp)) (gy2 _ (by simp)) (gy1 _ (by simp)) (gy0 _ (by simp))
    (gy0 (y0 + y1) (by simp)) (gy1 (y0 + y1) (by simp)) gyjsB
    (gz0 _ (by simp)) (gz2 _ (by simp)) (gz1 _ (by simp))
    (gz0 _ (by simp)) (gz2 _ (by simp)) (gz1 _ (by simp)) (gz0 _ (by simp))
    (gz0 (z0 + z1) (by simp)) (gz1 (z0 + z1) (by simp)) gzjtB

/-- **Row 0 is not mid-range** (for `q ≤ 21`): Lemma 4 of the note: one of the two
cells `y0`, `z0` lies below both `p1` and `p2`. -/
theorem rowSmall {p0 p1 p2 u v y0 y1 y2 z0 z1 z2 q : ℝ}
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) (hu : 0 < u) (hv : 0 < v)
    (hy0 : 1 < y0) (hy1 : 1 < y1) (hy2 : 1 < y2)
    (hz0 : 1 < z0) (hz1 : 1 < z1) (hz2 : 1 < z2)
    (hq : q = p0 + p1 + p2 + 6 + 2 * u + 2 * v)
    (e0 : y0 + z0 = p1 + p2 + 4 + u + v) (e1 : y1 + z1 = p0 + p2 + 4 + u + v)
    (e2 : y2 + z2 = p0 + p1 + 4 + u + v)
    (sy : y0 + y1 + y2 = q - u) (sz : z0 + z1 + z2 = q - v)
    (gy0 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p0 ∨ p0 + 3 + v < Y)
    (gy1 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p1 ∨ p1 + 3 + v < Y)
    (gy2 : ∀ Y ∈ [y0, y1, y2, y0 + y1, y0 + y2, y1 + y2, y0 + y1 + y2], Y < p2 ∨ p2 + 3 + v < Y)
    (gz0 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p0 ∨ p0 + 3 + u < Z)
    (gz1 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p1 ∨ p1 + 3 + u < Z)
    (gz2 : ∀ Z ∈ [z0, z1, z2, z0 + z1, z0 + z2, z1 + z2, z0 + z1 + z2], Z < p2 ∨ p2 + 3 + u < Z)
    (hq21 : q ≤ 21) : (y0 < p1 ∧ y0 < p2) ∨ (z0 < p1 ∧ z0 < p2) := by
  rcases gy1 y0 (by simp) with a1 | a1 <;> rcases gy2 y0 (by simp) with a2 | a2 <;>
    rcases gz1 z0 (by simp) with a3 | a3 <;> rcases gz2 z0 (by simp) with a4 | a4 <;>
    first
    | exact Or.inl ⟨a1, a2⟩
    | exact Or.inr ⟨a3, a4⟩
    | (exfalso; linarith)
    | (exfalso; have := lemma3a hp0 hp1 hp2 hu hv hy0 hy1 hy2 hz0 hz1 hz2 hq e0 e1 e2 sy sz gy0 gy1 gy2 gz0 gz1 gz2 (by linarith) (by linarith) (by linarith) (by linarith); linarith)
    | (exfalso; have := lemma3b hp0 hp1 hp2 hu hv hy0 hy1 hy2 hz0 hz1 hz2 hq e0 e1 e2 sy sz gy0 gy1 gy2 gz0 gz1 gz2 (by linarith) (by linarith) (by linarith) (by linarith); linarith)

end FairDivision.Alpha3.R2122
