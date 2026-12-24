import E99Hoop.RimThirty.Statement
import E99Hoop.Interfaces.WallFacts

/-!
# Theorem G from its parts (Lean push HG)

`rimPrice30_of`: `RimPrice30` from the lattice of a clean run (`Rim.RunLattice`), the first run, the few sharply turning sides, case (T) (`ShortRun.LongStep`), and the cases
(F), (H) at 30° (`ShortRun30`, `BlockRun30`).

Order of the constants: `ε; ι; σ, r, ϑ; K; s₀, Λ, ρ₀, D₀; x₀ = r/4; α; ρ; n`. Induction on the number of sides takes the place of a shortest bad run.

Rows proposed (the registry holds the reviewed verdict): none of its own; `GAINR:RIM`.
-/

open scoped EuclideanGeometry
open Real Filter

namespace E99Hoop

namespace RimThirty

open Rim ShortRun

noncomputable section

theorem fitsStrip_mono {A : Finset ℝ²} {H : RimData A} {ι σ σ' : ℝ} {a : ℤ} {N : ℕ} {θ : ℝ} {p : ℝ²} (h : H.FitsStrip ι σ a N θ p) (hσ : σ ≤ σ') :
    H.FitsStrip ι σ' a N θ p :=
  Fits.mono h subset_rfl hσ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ (sq_nonneg _)) (sq_nonneg _))

theorem clean_mono {A : Finset ℝ²} {H : RimData A} {ι ϑ ϑ' : ℝ} {a : ℤ} {N : ℕ} (h : H.Clean ι ϑ a N) (hϑ : ϑ ≤ ϑ') : H.Clean ι ϑ' a N :=
  h.trans (mul_le_mul_of_nonneg_right hϑ (Nat.cast_nonneg _))

theorem cost_nonneg {A : Finset ℝ²} (H : RimData A) (ι : ℝ) (a : ℤ) (N : ℕ) : 0 ≤ H.cost ι a N := by
  classical
  exact Finset.sum_nonneg fun T hT => (H.adm T (Finset.mem_filter.1 hT).1).exF_nonneg

theorem share_nonneg (V : Finset ℤ) (a : ℤ) (N : ℕ) : 0 ≤ share V a N := Nat.cast_nonneg _

theorem share_le (V : Finset ℤ) (a : ℤ) (N : ℕ) : share V a N ≤ V.card := by
  unfold share
  exact_mod_cast Finset.card_filter_le _ _

/-- A run whose sides are all exceptional has as many exceptional sides as sides. -/
theorem share_eq {V : Finset ℤ} {a : ℤ} {N : ℕ} (h : ∀ j, a ≤ j → j < a + N → j ∈ V) : share V a N = N := by
  unfold share
  have h1 : (V.filter fun j => a ≤ j ∧ j < a + N) = Finset.Ico a (a + N) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h2 => h2.2, fun h2 => ⟨h j h2.1 h2.2, h2⟩⟩
  rw [h1, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

/-- **The induction.** One hoop, all constants fixed: every run of the class inside the first run is not bad. -/
theorem notBad_all {A : Finset ℝ²} {H : RimData A} {ι σ ϑ η θr g N₀ K s₁ s₂ : ℝ} {V : Finset ℤ} {a₀ : ℤ} {M : ℕ} (hg1 : g < 1) (hN₀ : 1 ≤ N₀)
    (hsharp : ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a₀ ≤ a' → a' + N' ≤ a₀ + M → H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V)
    (hF : ∀ (a : ℤ) (N : ℕ), a₀ ≤ a → a + N ≤ a₀ + M → N₀ ≤ N → (N : ℝ) ≤ s₁ → H.turn a N ≤ K * N / H.D → Right H ι σ ϑ η θr a N → g * N < H.cost ι a N)
    (hH : ∀ (a : ℤ) (N : ℕ), a₀ ≤ a → a + N ≤ a₀ + M → N₀ ≤ N → s₁ ≤ N → (N : ℝ) ≤ s₂ → H.turn a N ≤ K * N / H.D → Right H ι σ ϑ η θr a N →
      g * N < H.cost ι a N)
    (hT : ∀ (a : ℤ) (N : ℕ), a₀ ≤ a → a + N ≤ a₀ + M → s₂ ≤ N → Right H ι σ ϑ η θr a N →
      (∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → N' < N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N') → NotBad H ι g V a N) :
    ∀ (N : ℕ) (a : ℤ), a₀ ≤ a → a + N ≤ a₀ + M → N₀ ≤ N → Right H ι σ ϑ η θr a N → NotBad H ι g V a N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a h1 h2 h3 h4
    rcases le_total s₂ N with h5 | h5
    · exact hT a N h1 h2 h5 h4 fun a' N' h6 h7 h8 h9 h10 => ih N' h8 a' (by omega) (by omega) h9 h10
    · have hN1 : (1 : ℝ) ≤ N := hN₀.trans h3
      rcases hsharp a N (by exact_mod_cast hN1) h1 h2 with h6 | h6
      · have h7 : g * N < H.cost ι a N := by
          rcases le_total (N : ℝ) s₁ with h8 | h8
          · exact hF a N h1 h2 h3 h8 h6 h4
          · exact hH a N h1 h2 h3 h8 h5 h6 h4
        have := share_nonneg V a N
        unfold NotBad
        linarith
      · unfold NotBad
        rw [share_eq h6]
        have := cost_nonneg H ι a N
        nlinarith

/-- `c_* < 1`, `c_* ≤ √3 b` for `b = .2044`. -/
theorem cStar_bounds (hu : CStarUpper) : cStar < 0.317 ∧ cStar ≤ √3 * 0.2044 := by
  unfold CStarUpper at hu
  have h : 1.732 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- **Theorem G from its parts.** -/
theorem rimPrice30_of (hu : CStarUpper) (hl : CStarFloor 0.2044) (h61 : RunLattice) (hfirst : FirstRun) (hsharp : SharpFew) (hT : LongStep 0.2044) (hF : ShortRun30)
    (hH : BlockRun30) : RimPrice30 := by
  intro A hA L ε₀ hε₀
  obtain ⟨hc1, hc2⟩ := cStar_bounds hu
  unfold CStarFloor at hl
  -- `ε`
  obtain ⟨ε, hε, hεε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 / 100 := ⟨min ε₀ (1 / 100), lt_min hε₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  -- `ι`
  obtain ⟨ιF, hιF, hF⟩ := hF (ε / 4) (by positivity)
  obtain ⟨ιH, hιH, hH⟩ := hH (ε / 4) (by positivity)
  obtain ⟨ιT, hιT, hT⟩ := hT
  obtain ⟨c₁, hc₁, hc₁1, h61⟩ := h61
  obtain ⟨σ₀, hσ₀, hfirst⟩ := hfirst
  obtain ⟨ι, hι, hι1, hι2, hι3, hι4, hι5⟩ : ∃ ι : ℝ, 0 < ι ∧ ι ≤ ιF ∧ ι ≤ ιH ∧ ι ≤ ιT ∧ ι ≤ 1 / 100 ∧ ι ≤ ε / 100 := by
    refine ⟨min ιF (min ιH (min ιT (min (1 / 100) (ε / 100)))), by positivity, min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- `σ`, `η`
  obtain ⟨σF, hσF, rF, hrF, ϑF, hϑF, NF, hF⟩ := hF ι hι hι1
  obtain ⟨σH, hσH, rH, hrH, ϑH, hϑH, hH⟩ := hH ι hι hι2
  obtain ⟨τ, hτ, hτ1, hτ2, hτ3, hτ4⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ σF ∧ τ ≤ σH ∧ τ ≤ ιT ∧ τ ≤ σ₀ := by
    refine ⟨min σF (min σH (min ιT σ₀)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 100 ∧ η ≤ τ :=
    ⟨min (1 / 200) τ, by positivity, (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩
  obtain ⟨ϑ₁, hϑ₁, N₁, h61⟩ := h61 ι hι hι4 η hη hη1
  set σ := c₁ * ι * η with hσdef
  have hσ : 0 < σ := by positivity
  have hσ1 : σ ≤ τ := by
    have h1 : c₁ * ι ≤ 1 := by nlinarith
    calc σ ≤ 1 * η := mul_le_mul_of_nonneg_right h1 hη.le
      _ ≤ τ := by linarith
  -- `ϑ`, `r`
  obtain ⟨ϑ, hϑ, hϑ2, hϑ3, hϑ4, hϑ5⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑF ∧ ϑ ≤ ϑH ∧ ϑ ≤ ϑ₁ ∧ ϑ ≤ ι * 0.2044 / 8 := by
    refine ⟨min ϑF (min ϑH (min ϑ₁ (ι * 0.2044 / 8))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ rF ∧ r ≤ rH := ⟨min rF rH, lt_min hrF hrH, min_le_left _ _, min_le_right _ _⟩
  -- `N₀`, `K`
  obtain ⟨N₀, hN₀1, hN₀2, hN₀3, hN₀4⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ NF ≤ N₀ ∧ N₁ ≤ N₀ ∧ 8 * η / r ≤ N₀ :=
    ⟨max 1 (max NF (max N₁ (8 * η / r))), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have huniq : Unique ι σ η N₀ := fun A H a N h1 h2 => (h61 A H a N (hN₀3.trans h1) h2).2
  obtain ⟨K, hsharp⟩ := hsharp (ε / 100) (by positivity)
  obtain ⟨s₀, hs₀, hF⟩ := hF K
  obtain ⟨Λ, ρ₀, hρ₀, DT, hT⟩ := hT ι hι hι3 η σ ϑ N₀ hη hη1 hσ (hσ1.trans hτ3) hϑ hϑ5 huniq
  obtain ⟨DH, hH⟩ := hH K (max Λ (1 / s₀))
  refine ⟨r / 4, by positivity, fun i => ?_⟩
  filter_upwards [hfirst A hA L i] with α hα hαK htilt
  by_contra hbad
  rw [not_le] at hbad
  -- the first run
  obtain ⟨ρ₁, hρ₁, hα⟩ := hα hαK ι σ ϑ N₀ hι hι4 hσ (hσ1.trans hτ4) hϑ
    (fun A H a N h1 h2 h3 => (h61 A H a N (hN₀3.trans h1) h2).1 (clean_mono h3 hϑ4)) (ε / 100) (by positivity)
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₀ ∧ ρ ≤ 1 / 1000 ∧ ρ ≤ r / 12 := by
    refine ⟨min ρ₁ (min ρ₀ (min (1 / 1000) (r / 12))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨DS, hsharp⟩ := hsharp ρ hρ (by linarith)
  obtain ⟨n, ⟨H, a₀, M, θr, p, hM1, hM2, hcl, hfit, hcost, hside⟩, hD⟩ :=
    ((hα ρ hρ hρ1).and (hA.diam.eventually_ge_atTop (max (2 * N₀ / ρ) (max DS (max DT DH))))).exists
  change max (2 * N₀ / ρ) (max DS (max DT DH)) ≤ H.D at hD
  have hD1 : 2 * N₀ / ρ ≤ H.D := (le_max_left _ _).trans hD
  have hD2 : DS ≤ H.D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hD3 : DT ≤ H.D := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have hD4 : DH ≤ H.D := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have hD0 : 0 < H.D := by
    have : 400 ≤ H.D := H.big
    linarith
  have hsD : 0 < √H.D := Real.sqrt_pos.2 hD0
  obtain ⟨V, hV1, hV2⟩ := hsharp (A n) H a₀ M hD2 hM1 hM2
  have hMN : N₀ ≤ M := by
    rw [div_le_iff₀ hρ] at hD1
    linarith
  have hM0 : (1 : ℝ) ≤ M := hN₀1.trans hMN
  set g := cStar - ε / 2 with hg
  -- tilts
  have key : ∀ (a : ℤ) (N : ℕ), a₀ ≤ a → a + N ≤ a₀ + M → N₀ ≤ N → Right H ι σ ϑ η θr a N →
      ∃ (θ : ℝ) (p : ℝ²), H.FitsStrip ι σ a N θ p ∧ tiltDist (H.α a - θ) (π / 6) ≤ r := by
    intro a N h1 h2 h3 h4
    obtain ⟨θ, p, h5, h6⟩ := h4.lat
    have hN1 : (1 : ℝ) ≤ N := hN₀1.trans h3
    have hNpos : 0 < N := by exact_mod_cast hN1
    refine ⟨θ, p, h5, ?_⟩
    have h7 : 4 * η / N ≤ r / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h8 := hN₀4.trans h3
      rw [div_le_iff₀ hr] at h8
      linarith
    have h8 := hside a h1 (by omega)
    have h9 : tiltDist (H.α a - θ) (H.α a - θr) = tiltDist θ θr := by
      rw [tiltDist, tiltDist, show H.α a - θ - (H.α a - θr) = -(θ - θr) by ring, AddCircle.coe_neg, norm_neg]
    have h10 := tiltDist_triangle (H.α a - θ) (H.α a - θr) (π / 6)
    have h11 := tiltDist_triangle (H.α a - θr) (L.tilt i α) (π / 6)
    linarith
  have hall := notBad_all (H := H) (ι := ι) (σ := σ) (ϑ := ϑ) (η := η) (θr := θr) (g := g) (N₀ := N₀) (K := K) (s₁ := s₀ * √H.D) (s₂ := max Λ (1 / s₀) * √H.D) (V := V)
    (a₀ := a₀) (M := M) (by rw [hg]; linarith) hN₀1 hV2
    (fun a N h1 h2 h3 h4 h5 h6 => by
      obtain ⟨θ, p, h7, h8⟩ := key a N h1 h2 h3 h6
      have hN1 : (1 : ℝ) ≤ N := hN₀1.trans h3
      have hNpos : 0 < N := by exact_mod_cast hN1
      have h9 := hF (A n) H a N a θ p (hN₀2.trans h3) h4 h5 (clean_mono h6.clean hϑ2) (fitsStrip_mono h7 (hσ1.trans hτ1)) le_rfl (by omega) (h8.trans hr1)
      rw [hg]
      nlinarith)
    (fun a N h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨θ, p, h8, h9⟩ := key a N h1 h2 h3 h7
      have hN1 : (1 : ℝ) ≤ N := hN₀1.trans h3
      have hNpos : 0 < N := by exact_mod_cast hN1
      have h10 : √H.D ≤ max Λ (1 / s₀) * N := by
        have h11 : √H.D ≤ 1 / s₀ * N := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs₀]
          linarith
        exact h11.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      have h12 := hH (A n) H a N a θ p hD4 h10 h5 h6 (clean_mono h7.clean hϑ3) (fitsStrip_mono h8 (hσ1.trans hτ2)) le_rfl (by omega) (h9.trans hr2)
      rw [hg]
      nlinarith)
    (fun a N h1 h2 h3 h4 h5 => by
      refine hT (A n) H g θr V a N (by rw [hg]; linarith) (by rw [hg]; linarith) hD3
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hsD.le).trans h3) ?_ h4 h5
      have h6 : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
      exact h6.trans (hM2.trans (mul_le_mul_of_nonneg_right hρ2 hD0.le)))
  have h1 := hall M a₀ le_rfl le_rfl hMN ⟨hcl, θr, p, hfit, by
    rw [tiltDist_self]
    positivity⟩
  -- the first run is bad
  unfold NotBad at h1
  have h2 := (share_le V a₀ M).trans hV1
  have h3 : L.a α * (1 + 10 * ι) + ε / 100 ≤ g - ε / 100 := by
    rw [hg]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ M)
  linarith

end

end RimThirty

end E99Hoop
