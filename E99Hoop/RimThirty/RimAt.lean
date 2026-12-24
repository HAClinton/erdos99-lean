import E99Hoop.RimThirty.SubRun
import E99Hoop.Block.RimOwnLat
import E99Hoop.RimThirty.Disk
import E99Hoop.Price.CollarGrid
import E99Hoop.Box.SmallBox

/-!
# The rim over the class of the strips near 30° (Lean push HG)

`rim_at`: at a rim point of the block where the class of the strips `p` has the trace, whose lattice makes a tilt near 30° with the sides, the rim has at least the density that good
boxes cost. The run round the point is that of `SubRun.lean`; the lattice under it comes from Lemma 2.3 (`Box.collarFits`, push HBOX), the lower collar is clean since the block has
density 0 there (`RimPoint.thin`); `box_ge` (`RimBox.lean`) puts the box on the run.

Used: `Disk.lean`; `Rw.frame_near`, `Rw.eq_smul_of_lvl` (push HBLK).
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of `GAINR:RIM`, case (H).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace RimThirty

open Rim Block

noncomputable section

theorem isCompact_slab (x : ℝ²) (φ l a c : ℝ) : IsCompact (slab x φ l a c) :=
  (isCompact_closedBall x (l + (|a| + |c|))).of_isClosed_subset (Price.Col.isClosed_slab x φ l a c) fun z hz =>
    Price.mem_ball_of_slab hz (k := |a| + |c|) (by linarith [neg_abs_le a, abs_nonneg c]) (by linarith [le_abs_self c, abs_nonneg a]) le_rfl

/-- The closing arithmetic: from the box at one size to the density. -/
theorem num_box {c ιb δ r N d' ℓ : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hιb : 0 < ιb) (hιb1 : ιb ≤ 1 / 100) (hδ0 : 0 < δ) (hr0 : 0 < r) (N1 : r - 1 ≤ N) (N2 : N ≤ r)
    (hd3 : N * (1 - δ) ≤ d') (hℓ : ℓ = d' - 12 * (ιb * N) - 100) : c * (1 - 12 * ιb) * r - 101 - 3 * δ * r ≤ c * ℓ - 2 * δ * N := by
  have k5 : N * (1 - 12 * ιb) - δ * r - 100 ≤ ℓ := by
    have : N * δ ≤ r * δ := mul_le_mul_of_nonneg_right N2 hδ0.le
    rw [hℓ]
    linarith
  have k6 := mul_le_mul_of_nonneg_left k5 hc
  have k7 : c * (1 - 12 * ιb) * (r - 1) ≤ c * (1 - 12 * ιb) * N := mul_le_mul_of_nonneg_left N1 (mul_nonneg hc (by linarith))
  have k8 : c * (1 - 12 * ιb) ≤ 1 * 1 := mul_le_mul hc1 (by linarith) (by linarith) (by norm_num)
  have k9 : c * (δ * r + 100) ≤ 1 * (δ * r + 100) := mul_le_mul_of_nonneg_right hc1 (by positivity)
  have k10 : 2 * δ * N ≤ 2 * δ * r := mul_le_mul_of_nonneg_left N2 (by positivity)
  linarith

theorem num_mass {M D t ιb ρ R r : ℝ} (hR : 0 < R) (hr : r = ρ * R) (h : M ≤ (D + t) * (2 * ((1 / 2 + 4 * ιb) * ρ))) :
    (M + t * ρ) * R ≤ ((1 + 8 * ιb) * (D + t) + t) * r := by
  have := mul_le_mul_of_nonneg_right h hR.le
  rw [hr]
  linarith

theorem num_low {m ϑ ϑc ρ R r ℓ : ℝ} (hϑ : 0 < ϑ) (hρ : 0 < ρ) (hR : 0 < R) (hr : r = ρ * R) (hϑc : ϑc ≤ ϑ / 8) (hm : m < ϑc * ρ) (hℓ : r / 2 ≤ ℓ) :
    (m + ϑ / 8 * ρ) * R ≤ ϑ * ℓ := by
  have k0 := mul_le_mul_of_nonneg_right hϑc hρ.le
  have k1 : m + ϑ / 8 * ρ ≤ ϑ / 4 * ρ := by linarith
  have k2 := mul_le_mul_of_nonneg_right k1 hR.le
  have k3 := mul_le_mul_of_nonneg_left hℓ hϑ.le
  have k4 : 0 ≤ ϑ * r := by rw [hr]; positivity
  have k5 : ϑ / 4 * ρ * R = ϑ * r / 4 := by rw [hr]; ring
  linarith

theorem num_fit {η₂ ιb ρ R r ℓ : ℝ} (hη₂ : 0 < η₂) (hr0 : 0 < r) (hr : r = ρ * R) (hℓ : r / 2 ≤ ℓ) : η₂ * (ιb / 2) ^ 2 / 4 * (R * ρ) ^ 2 ≤ η₂ * (ιb / 2) ^ 2 * ℓ ^ 2 := by
  have k1 : (R * ρ) ^ 2 ≤ 4 * ℓ ^ 2 := by
    rw [mul_comm, ← hr]
    nlinarith
  have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ η₂ * (ιb / 2) ^ 2 / 4 by positivity)
  linarith

set_option maxHeartbeats 2000000 in
/-- One small size. -/
theorem rim_scale30 {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) {x : ℝ²} {ιb ϑ η₂ η c L xB δ ρ t D : ℝ} (hx0 : x = pos 0 S.φ x • e S.φ)
    (hιb : 0 < ιb) (hιb1 : ιb ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 ≤ η) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hxB : 0 < xB) (hB : BoxBound (ιb / 2) ϑ η₂ η c L xB)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 40) (htilt : ∀ n, tiltDist (S.β n - θ n) (π / 6) ≤ xB / 4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) (h1 : 2 * ρ ≤ pos 0 S.φ x)
    (h2 : 2 * ρ ≤ S.lam - pos 0 S.φ x) (hK : ρ * Ge.K₁ S ≤ δ ^ 2 / 2) (ht : 0 < t) {ϑc : ℝ}
    (hcol : ∃ d : ℕ → ℝ, Box.FitsSlab S.R S.A S.o η₂ (η₂ * (ιb / 2) ^ 2 / 4) d x S.φ (3 / 5) (-(2 * ιb)) (-ιb) ρ ∧ Limit.Near S.R d (B.K.dir B.p))
    (hϑc : ϑc ≤ ϑ / 8) (hsub : slab x S.φ ((3 / 5 + ιb / 2) * ρ) ((-(2 * ιb) - ιb / 2) * ρ) ((-ιb + ιb / 2) * ρ) ⊆ S.G ι)
    (hmass : (B.μ.restrict (S.G ι)).real (slab x S.φ ((3 / 5 + ιb / 2) * ρ) ((-(2 * ιb) - ιb / 2) * ρ) ((-ιb + ιb / 2) * ρ)) < ϑc * ρ)
    (hball : Metric.closedBall x ((1 / 2 + 4 * ιb) * ρ) ⊆ S.G' ι) (hdens : B.μ.real (Metric.closedBall x ((1 / 2 + 4 * ιb) * ρ)) ≤ (D + t) * (2 * ((1 / 2 + 4 * ιb) * ρ))) :
    c * (1 - 12 * ιb) - 4 * δ ≤ (1 + 8 * ιb) * (D + t) + t := by
  obtain ⟨d, ⟨hfit, hd⟩⟩ := hcol
  obtain ⟨C, hC⟩ := Limit.Near.trans (Eventually.of_forall fun n => (Ge.R_pos S n).le) hd B.near
  have hκ : 0 < min (ιb * ρ / 100) (xB / 4) := by positivity
  have hκ1 : min (ιb * ρ / 100) (xB / 4) ≤ ιb * ρ / 100 := min_le_left _ _
  have hκ2 : min (ιb * ρ / 100) (xB / 4) ≤ xB / 4 := min_le_right _ _
  set κ := min (ιb * ρ / 100) (xB / 4) with hκd
  have hιρ : 0 < ιb * ρ := mul_pos hιb hρ
  have m1 := B.lim.exIn_lt_compact (isCompact_slab _ _ _ _ _) hsub (η := ϑ / 8 * ρ) (by positivity)
    (U := fun n => slab (S.o n + S.R n • x) S.φ (S.R n * (3 / 5 * ρ)) (S.R n * (-(2 * ιb) * ρ)) (S.R n * (-ιb * ρ))) (Eventually.of_forall fun n z hz => by
      have hR := Ge.R_pos S n
      rw [mem_slab, Price.pos_scale hR.ne', Price.lvl_scale hR.ne', abs_mul, abs_of_pos hR] at hz
      obtain ⟨z1, z2, z3⟩ := hz
      have z1 := le_of_mul_le_mul_left z1 hR
      have z2 := le_of_mul_le_mul_left z2 hR
      have z3 := le_of_mul_le_mul_left z3 hR
      exact mem_slab.2 ⟨by linarith, by linarith, by linarith⟩)
  have m2 := exIn_lt_rim B (y := x) (s := (1 / 2 + 4 * ιb) * ρ) (η := t * ρ) (by positivity) hball
    (U := fun n => Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * ιb) * ρ)) (Eventually.of_forall fun n => subset_rfl)
  have big := (Ge.ev_R S (400 / (ιb * ρ))).and ((Ge.ev_R S (4 * C / xB)).and ((Ge.ev_R S ((2 * L + 1) / ρ)).and (Ge.ev_R S (101 / (δ * ρ)))))
  obtain ⟨n, ⟨a, N, β, d', F, N1, N2, F1, F2, F3⟩, m1, m2, ⟨oL, hfit⟩, hC, b1, b2, b3, b4⟩ :=
    ((sub_run S hρ hρ1 h1 h2 hκ hδ0 hδ hK).and (m1.and (m2.and (hfit.and (hC.and big))))).exists
  have hR := Ge.R_pos S n
  rw [div_le_iff₀ (by positivity)] at b1 b4
  rw [div_le_iff₀ hxB] at b2
  rw [div_le_iff₀ hρ] at b3
  rw [← hx0] at F1
  -- lengths, with `r = ρ √D`
  obtain ⟨r, hr⟩ : ∃ r, r = ρ * S.R n := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at N1 N2
  have b1' : 400 ≤ ιb * r := by rw [hr]; linarith
  have b4' : 101 ≤ δ * r := by rw [hr]; linarith
  have b3' : 2 * L + 1 ≤ r := by rw [hr]; linarith
  have hr1 : 40000 ≤ r := by nlinarith
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = ιb * N := ⟨_, rfl⟩
  have u1 : u ≤ ιb * r := by rw [hu]; exact mul_le_mul_of_nonneg_left N2 hιb.le
  have u2 : 99 / 100 * (ιb * r) ≤ u := by
    have : ιb * (r - 1) ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_left N1 hιb.le
    linarith
  have u3 : ιb * r ≤ r / 100 := by nlinarith
  obtain ⟨hd1, hd2⟩ := F.d_bounds
  have hδ4 : 8 * (δ ^ 2) ^ 2 ≤ δ := by
    have k1 : δ ^ 2 ≤ δ / 40 := by nlinarith
    have k2 : δ ^ 2 ≤ 1 / 1600 := by nlinarith
    have k3 : δ ^ 2 * δ ^ 2 ≤ 1 / 1600 * (δ / 40) := mul_le_mul k2 k1 (sq_nonneg _) (by norm_num)
    nlinarith
  have hd3 : N * (1 - δ) ≤ d' := (mul_le_mul_of_nonneg_left (by linarith) hN0.le).trans hd1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = d' - 12 * (ιb * N) - 100 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 19 / 10 * (ιb * N) := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Price.pt (Fr.mid (S.H n) a β d') (β - π) (-(ℓ / 2)) (-h) := ⟨_, rfl⟩
  have hℓ' : ℓ = d' - 12 * u - 100 := by rw [hℓ, hu]
  have hh' : h = 19 / 10 * u := by rw [hh, hu]
  have hNδ : N * δ ≤ N / 40 := by nlinarith
  have hℓ1 : r / 2 ≤ ℓ := by nlinarith
  have hℓ2 : ℓ ≤ r := by linarith
  -- the box in the frame of the limit
  set z₀ := Fr.mid (S.H n) a β d' with hz₀
  have hκR : κ * S.R n ≤ ιb * r / 100 := by
    have := mul_le_mul_of_nonneg_right hκ1 hR.le
    rw [hr]
    linarith
  have hin : ∀ z y₁ y₂, 0 ≤ y₁ → y₂ ≤ 2 * h → z ∈ boxPart a₀ (β - π) ℓ y₁ y₂ → |pos z₀ (β - π) z| ≤ ℓ / 2 ∧ -h + y₁ ≤ lvl z₀ (β - π) z ∧ lvl z₀ (β - π) z < -h + y₂ ∧
      |pos z₀ (β - π) z - pos (S.o n + S.R n • x) S.φ z| ≤ ιb * r / 50 ∧ |lvl z₀ (β - π) z - lvl (S.o n + S.R n • x) S.φ z| ≤ ιb * r / 50 := by
    intro z y₁ y₂ y1 y2 hz
    rw [ha₀] at hz
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := mem_box.1 hz
    have k5 : |pos z₀ (β - π) z| ≤ ℓ / 2 := abs_le.2 ⟨k1, by linarith⟩
    have k6 : |lvl z₀ (β - π) z| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
    have k7 : dist z z₀ ≤ S.R n := by
      have := Price.dist_le_pos_lvl z₀ (β - π) z z₀
      rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at this
      have k8 : r ≤ S.R n := by
        rw [hr]
        nlinarith
      linarith
    obtain ⟨k8, k9⟩ := Rw.frame_near F1 F2 k7
    exact ⟨k5, k3, k4, k8.trans (by linarith), k9.trans (by linarith)⟩
  have hh0 : 0 ≤ h := by linarith
  have hlow : ∀ z ∈ boxPart a₀ (β - π) ℓ 0 (ιb / 2 * ℓ), z ∈ slab (S.o n + S.R n • x) S.φ (S.R n * (3 / 5 * ρ)) (S.R n * (-(2 * ιb) * ρ)) (S.R n * (-ιb * ρ)) := by
    intro z hz
    have k0 : ιb / 2 * ℓ ≤ ιb * r / 2 := by nlinarith
    obtain ⟨k1, k2, k3, k4, k5⟩ := hin z _ _ le_rfl (by linarith) hz
    have k1' := abs_le.1 k1
    have k4' := abs_le.1 k4
    have k5' := abs_le.1 k5
    have e1 : S.R n * (3 / 5 * ρ) = 3 / 5 * r := by rw [hr]; ring
    have e2 : S.R n * (-(2 * ιb) * ρ) = -(2 * (ιb * r)) := by rw [hr]; ring
    have e3 : S.R n * (-ιb * ρ) = -(ιb * r) := by rw [hr]; ring
    rw [mem_slab, e1, e2, e3, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [k1'.1, k1'.2, k4'.1, k4'.2, k5'.1, k5'.2, k0, k2, k3, hh', u1, u2, u3, hℓ2, b1', hr0]
  have hall : ∀ z ∈ boxPart a₀ (β - π) ℓ 0 (2 * h), z ∈ Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * ιb) * ρ) := by
    intro z hz
    obtain ⟨k1, k2, k3, k4, k5⟩ := hin z _ _ le_rfl le_rfl hz
    have k6 : |lvl z₀ (β - π) z| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Box.disk, Metric.mem_closedBall]
    have k7 := Price.dist_le_pos_lvl (S.o n + S.R n • x) S.φ z (S.o n + S.R n • x)
    rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at k7
    have k8 : |pos (S.o n + S.R n • x) S.φ z| ≤ ℓ / 2 + ιb * r / 50 := by
      have k1' := abs_le.1 k1
      have k4' := abs_le.1 k4
      rw [abs_le]
      constructor <;> linarith only [k1'.1, k1'.2, k4'.1, k4'.2]
    have k9 : |lvl (S.o n + S.R n • x) S.φ z| ≤ h + ιb * r / 50 := by
      have k1' := abs_le.1 k6
      have k4' := abs_le.1 k5
      rw [abs_le]
      constructor <;> linarith only [k1'.1, k1'.2, k4'.1, k4'.2]
    have e1 : S.R n * ((1 / 2 + 4 * ιb) * ρ) = r / 2 + 4 * (ιb * r) := by rw [hr]; ring
    rw [e1]
    linarith
  -- the tilt
  have hdθ : tiltDist (θ n) (d n) ≤ xB / 4 := by
    rw [tiltDist_comm]
    refine le_of_mul_le_mul_left (hC.trans ?_) hR
    linarith
  have htn : tiltDist (S.β n - d n) (π / 6) ≤ xB / 2 := by
    have k1 := tiltDist_triangle (S.β n - d n) (S.β n - θ n) (π / 6)
    have k2 : tiltDist (S.β n - d n) (S.β n - θ n) = tiltDist (θ n) (d n) := by
      unfold tiltDist
      congr 2
      ring
    linarith [htilt n]
  obtain ⟨xs, x1, x2⟩ := exists_x htn F3
  -- the box
  have key := box_ge (p := oL) F hδ0 hδ hιb hιb1 (by rw [← hu]; linarith) (by
      change _ ≤ S.R n / 100
      refine N2.trans ?_
      rw [hr]
      nlinarith) hη hη₂.le hB (by linarith) hϑ.le hℓ hh ha₀ ?_ ?_ (by linarith) x2
  · have k1 : exIn (S.H n).tri (boxPart a₀ (β - π) ℓ 0 (2 * h)) ≤ exIn (S.H n).tri (Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * ιb) * ρ)) :=
      exIn_mono' (S.H n).del (S.H n).adm fun z _ hz => hall z hz
    have k2 : exIn (S.H n).tri (Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * ιb) * ρ)) <
      (B.μ.real (Metric.closedBall x ((1 / 2 + 4 * ιb) * ρ)) + t * ρ) * S.R n := m2
    have k3 := num_mass hR hr hdens
    have k4 := num_box hc hc1 hιb hιb1 hδ0 hr0 N1 N2 hd3 hℓ
    refine le_of_mul_le_mul_right ?_ hr0
    have k5 : c * (1 - 12 * ιb) * r - 101 - 3 * δ * r ≤ ((1 + 8 * ιb) * (D + t) + t) * r := k4.trans (key.trans (k1.trans (k2.le.trans k3)))
    linarith only [k5, b4']
  · exact (exIn_mono' (S.H n).del (S.H n).adm fun z _ hz => hlow z hz).trans ((le_of_lt m1).trans (num_low hϑ hρ hR hr hϑc hmass hℓ1))
  · exact hfit.mono hlow le_rfl (num_fit hη₂ hr0 hr hℓ1)

/-- **The rim over the class of the strips near 30°.** -/
theorem rim_at {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) {x : ℝ²} {ιb ϑ η₂ η c L xB δ D : ℝ} (hx : RimPoint S ι B.μ (B.K.E B.p) x)
    (hD : Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D))
    (hιb : 0 < ιb) (hιb1 : ιb ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 ≤ η) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hxB : 0 < xB) (hB : BoxBound (ιb / 2) ϑ η₂ η c L xB)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 40) (htilt : ∀ n, tiltDist (S.β n - θ n) (π / 6) ≤ xB / 4) : c * (1 - 12 * ιb) - 4 * δ ≤ (1 + 8 * ιb) * D := by
  obtain ⟨ϑc, hϑc, hcol⟩ := Box.collarFits (3 / 5) (-(2 * ιb)) (-ιb) (ιb / 2) (by norm_num) (by linarith) (by positivity) η₂ hη₂ (η₂ * (ιb / 2) ^ 2 / 4) (by positivity)
  have hx1 : 0 < pos 0 S.φ x ∧ pos 0 S.φ x < S.lam := ⟨hx.mem.1, hx.mem.2.1⟩
  have small : ∀ u v : ℝ, 0 ≤ u → 0 < v → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * u ≤ v := fun u v hu hv => by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < v / (u + 1) by positivity)] with ρ hρ
    have h1 := (lt_div_iff₀ (by positivity)).1 hρ.2
    have h2 : 0 < ρ := hρ.1
    linarith
  have hs : 0 < 1 / 2 + 4 * ιb := by linarith
  have key : ∀ t : ℝ, 0 < t → c * (1 - 12 * ιb) - 4 * δ ≤ (1 + 8 * ιb) * (D + t) + t := by
    intro t ht
    have hdens := (hD.comp (Price.tendsto_mul_nhdsGT hs)).eventually_lt_const (show D < D + t by linarith)
    have hballs := Price.tendsto_mul_nhdsGT hs |>.eventually (ball_sub_rim hx)
    have hcs := collar_rim hx (l := 3 / 5) (a := ιb) (c := 2 * ιb) (ϑ := min ϑc (ϑ / 8)) (by norm_num) hιb (by linarith) (by positivity)
    obtain ⟨ρ, h1, h2, ⟨h3, h4, h5⟩, h6, h7, h8, h9, hρ⟩ := (hdens.and (hballs.and (hcs.and ((small 1 (1 / 100) (by norm_num) (by norm_num)).and
      ((small 2 _ (by norm_num) hx1.1).and ((small 2 (S.lam - pos 0 S.φ x) (by norm_num) (by linarith [hx1.2])).and
        ((small (Ge.K₁ S) (δ ^ 2 / 2) (Ge.K₁_nonneg S) (by positivity)).and self_mem_nhdsWithin))))))).exists
    have hρ : 0 < ρ := hρ
    rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h1
    obtain ⟨d, f1, f2⟩ := hcol B.lim B.K x S.φ ρ hρ h3 (h4.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le))
    exact rim_scale30 B (Rw.eq_smul_of_lvl hx.rim) hιb hιb1 hϑ hη₂ hη hc hc1 hxB hB hδ0 hδ htilt hρ (by linarith) (by linarith) (by linarith) h9 ht
      ⟨d, f1, f2 B.p h5⟩ (min_le_right _ _) h3 h4 h2 h1.le
  have hlim : Tendsto (fun t : ℝ => (1 + 8 * ιb) * (D + t) + t) (𝓝[>] 0) (𝓝 ((1 + 8 * ιb) * (D + 0) + 0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)
  linarith

end

end RimThirty

end E99Hoop
