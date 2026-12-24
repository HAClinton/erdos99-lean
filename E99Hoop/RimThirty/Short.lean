import E99Hoop.RimThirty.RimBox
import E99Hoop.RimThirty.Assembly

/-!
# Case (F) near tilt 30° (Lean push HG)

**`shortRun30 : BoxPrice b → ShortRun30`** (for `b > 0`): Proposition B, applied to the box over the run of `RimBox.lean`.

Order of the constants: `ε; ι; κ = ι/2, η; N_B, x_B` (Proposition B for `ε/8`)`; σ, ϑ, r = x_B/2; δ; N₀; K; s₀`.

Rows proposed (the registry holds the reviewed verdict): none of its own; `GAINR:RIM`, case (F).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace RimThirty

open Rim

noncomputable section

/-- A tilt near 30° against `α`, written for the frame `β - 180°`. -/
theorem exists_x {α β θ r y : ℝ} (h : tiltDist (α - θ) (π / 6) ≤ r) (hα : |α - β| ≤ y) :
    ∃ x : ℝ, |x| ≤ r + y ∧ tiltDist θ (β - π + π / 6 + x) = 0 := by
  obtain ⟨x, k, h1, h2⟩ := exists_offset (β - θ) (π / 6)
  refine ⟨-x, ?_, ?_⟩
  · rw [abs_neg, ← h2]
    have h3 := tiltDist_triangle (β - θ) (α - θ) (π / 6)
    have h4 : tiltDist (β - θ) (α - θ) ≤ |α - β| := by
      refine (tiltDist_le_abs _ _).trans (le_of_eq ?_)
      rw [show β - θ - (α - θ) = -(α - β) by ring, abs_neg]
    linarith
  · have h3 : θ = β - π + π / 6 + -x + ((2 - k : ℤ) : ℝ) * (π / 3) := by
      push_cast
      linarith
    conv_lhs => rw [h3]
    rw [tiltDist_add_int, tiltDist_self]

set_option maxHeartbeats 1600000 in
/-- **Case (F).** -/
theorem shortRun30 {b : ℝ} (hb : 0 < b) (hu : CStarUpper) (hl : 0 ≤ cStar) (hBP : BoxPrice b) : ShortRun30 := by
  obtain ⟨hc1, -⟩ := cStar_bounds hu
  intro ε₀ hε₀
  obtain ⟨c₁, hc₁, hBP⟩ := hBP
  obtain ⟨ε, hε, hεε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 / 100 := ⟨min ε₀ (1 / 100), lt_min hε₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε / 100, by positivity, fun ι hι hι1 => ?_⟩
  obtain ⟨η₀, hη₀, hBP⟩ := hBP (ι / 2) (by positivity) (by linarith) (ε / 8) (by positivity) (by linarith)
  obtain ⟨NB, xB, hxB, hBP⟩ := hBP η₀ hη₀ le_rfl
  have hB : BoxBound (ι / 2) (ι / 2 * b / 16) (c₁ * (ι / 2) * η₀) η₀ (cStar - ε / 8) NB xB := hBP
  set η₂ := c₁ * (ι / 2) * η₀ with hη₂
  have hη₂0 : 0 < η₂ := by positivity
  set δ := min (1 / 40) (min (ε / 32) (xB / 16)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδ2 : δ ≤ ε / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ xB / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ4 : δ ^ 2 ≤ δ / 40 := by nlinarith
  refine ⟨η₂ / 16, by positivity, xB / 2, by positivity, ι / 2 * b / 32, by positivity, max (200 / ι) (max (2 * NB) (800 / ε)), fun K => ?_⟩
  obtain ⟨s₁, hs₁, -, hs⟩ := Fr.exists_short (η := δ ^ 2) (by positivity) K
  refine ⟨min s₁ (1 / 100), by positivity, fun A H a N i θ p hN hNs hturn hcl hfit i1 i2 htilt => ?_⟩
  have hN1 : 200 / ι ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 * NB ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : 800 / ε ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  rw [div_le_iff₀ hι] at hN1
  rw [div_le_iff₀ hε] at hN3
  have hN0 : (80000 : ℝ) ≤ N := by nlinarith
  have hsq := Real.sqrt_nonneg H.D
  have hNs1 : (N : ℝ) ≤ s₁ * √H.D := hNs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq)
  have hNs2 : (N : ℝ) ≤ √H.D / 100 := by
    refine hNs.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hsq).trans (le_of_eq ?_))
    ring
  obtain ⟨g1, g2⟩ := hs H.D N H.D_ge (by linarith) hNs1
  have hNpos : (0 : ℝ) < N := by linarith
  have hNat : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hhalf : 0 < δ ^ 2 / (2 * N) := by positivity
  have hsum : δ ^ 2 / (2 * N) + δ ^ 2 / (2 * N) = δ ^ 2 / N := by
    field_simp
    norm_num
  have hT : δ ^ 2 / N ≤ δ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  obtain ⟨β, d, hd, hc, hang, hlev⟩ := Fr.exists_chord H (a := a) (N := N) hNat (δ := δ ^ 2 / (2 * N)) (T := δ ^ 2 / N) hhalf (by linarith) (by nlinarith)
  rw [mul_div_cancel₀ _ hNpos.ne'] at hlev
  have hnear : 33 / 10 / √√H.D ≤ 1 / 100 := by
    have h1 : (8000000 : ℝ) ≤ √H.D := by linarith
    have h2 : (330 : ℝ) ≤ √√H.D := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have F : Fr.Flat H a N β d (δ ^ 2) :=
    { η0 := by positivity
      η1 := by nlinarith
      d0 := hd
      N1 := hNat
      ND := g1
      chord := hc
      lev := hlev
      ang := fun j j1 j2 => (hang j j1 j2).trans (by nlinarith [sq_nonneg δ])
      near := hnear }
  obtain ⟨x, hx1, hx2⟩ := exists_x htilt (hang i i1 i2)
  have hx : |x| ≤ xB := by linarith
  have key := cost_ge F hδ0 hδ1 hι (by linarith) (by linarith) hNs2 hη₀.le hη₂0.le hB hN2 hcl (by linarith) (by positivity) hfit (by linarith) (by linarith) hx hx2
  -- the numbers
  obtain ⟨d1, -⟩ := F.d_bounds
  have e1 : (N : ℝ) * (1 - ε / 100) ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hNpos.le) d1
    have : (δ ^ 2) ^ 2 ≤ δ / 40 * (1 / 40) := by nlinarith [sq_nonneg δ]
    nlinarith
  have e2 : ι * N ≤ ε / 100 * N := mul_le_mul_of_nonneg_right hι1 hNpos.le
  have e3 : N * (1 - ε * 27 / 100) ≤ d - 12 * (ι * N) - 100 := by nlinarith
  have hcε : 0 ≤ cStar - ε / 8 ∨ cStar - ε / 8 < 0 := le_or_gt _ _
  have hcost := cost_nonneg H ι a N
  rcases hcε with h1 | h1
  · have e4 := mul_le_mul_of_nonneg_left e3 h1
    have e5 : (cStar - ε₀) * N ≤ (cStar - ε) * N := mul_le_mul_of_nonneg_right (by linarith) hNpos.le
    have e6 : (cStar - ε) * N ≤ (cStar - ε / 8) * (N * (1 - ε * 27 / 100)) - 2 * δ * N := by
      have e7 : cStar - ε + 2 * δ ≤ (cStar - ε / 8) * (1 - ε * 27 / 100) := by nlinarith
      nlinarith
    linarith
  · have : (cStar - ε₀) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
    linarith

end

end RimThirty

end E99Hoop
