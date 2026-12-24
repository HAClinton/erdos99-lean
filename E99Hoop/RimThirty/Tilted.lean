import E99Hoop.RimThirty.RimBox
import E99Hoop.Box.SmallBox

/-!
# A boundary between a class along the sides and one near 30°, in a frame that turns (Lean push HG)

`tilted_price`: push HBOX's `small_price` (9.8 (a)), where the direction of the upper class is `ψ n`, which need not be constant: only `e (ψ n) → e φ₀`. The small boxes stand along
`ψ n`. If they cost at least `B` times their length, then `B ⟨c, e (φ₀ + 90°)⟩ ≤ 1` at a flat point with the normal `c` that points into the upper class.

The proof is that of `Box/SmallBox.lean` (push HBOX), with positions and levels in the frame `ψ n` for the coordinates; `Sb.slab_of_high` is used as it stands.
Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace RimThirty

noncomputable section

/- ### Two frames at one point -/

theorem pos_frame (z₀ : ℝ²) (ψ γ : ℝ) (z : ℝ²) : pos z₀ γ z = pos z₀ ψ z * Real.cos (γ - ψ) + lvl z₀ ψ z * Real.sin (γ - ψ) := by
  simp only [Price.pos_eq, Price.lvl_eq, Real.cos_sub, Real.sin_sub]
  linear_combination (-((z 0 - z₀ 0) * Real.cos γ + (z 1 - z₀ 1) * Real.sin γ)) * Real.sin_sq_add_cos_sq ψ

theorem lvl_frame (z₀ : ℝ²) (ψ γ : ℝ) (z : ℝ²) : lvl z₀ γ z = lvl z₀ ψ z * Real.cos (γ - ψ) - pos z₀ ψ z * Real.sin (γ - ψ) := by
  simp only [Price.pos_eq, Price.lvl_eq, Real.cos_sub, Real.sin_sub]
  linear_combination (-(-((z 0 - z₀ 0) * Real.sin γ) + (z 1 - z₀ 1) * Real.cos γ)) * Real.sin_sq_add_cos_sq ψ

theorem slab_high {z₀ z : ℝ²} {ψ γ r : ℝ} (hr : 0 < r) (hφ : 1 / 2 ≤ Real.cos (γ - ψ)) (h0 : |pos z₀ ψ z| ≤ r / 2) (h1 : 39 / 10 * r ≤ lvl z₀ ψ z) (h2 : lvl z₀ ψ z ≤ 4 * r) :
    z ∈ slab z₀ γ (5 * r) (1 * r) (5 * r) := by
  have h := Box.Sb.slab_of_high (z₀ := 0) (z := !₂[pos z₀ ψ z, lvl z₀ ψ z]) hr hφ (by simpa using h0) (by simpa using h1) (by simpa using h2)
  have e1 : pos 0 (γ - ψ) !₂[pos z₀ ψ z, lvl z₀ ψ z] = pos z₀ γ z := by
    rw [Price.pos_eq, pos_frame z₀ ψ γ z]
    simp
  have e2 : lvl 0 (γ - ψ) !₂[pos z₀ ψ z, lvl z₀ ψ z] = lvl z₀ γ z := by
    rw [Price.lvl_eq, lvl_frame z₀ ψ γ z]
    simp
    ring
  rw [mem_slab, e1, e2] at h
  exact mem_slab.2 h

theorem slab_low {z₀ z : ℝ²} {ψ γ r : ℝ} (hr : 0 < r) (hφ : 1 / 2 ≤ Real.cos (γ - ψ)) (h0 : |pos z₀ ψ z| ≤ r / 2) (h1 : lvl z₀ ψ z ≤ -(39 / 10 * r)) (h2 : -(4 * r) ≤ lvl z₀ ψ z) :
    z ∈ slab z₀ γ (5 * r) (-(5 * r)) (-(1 * r)) := by
  have h := slab_high (z₀ := z₀) (z := z) (ψ := ψ + π) (γ := γ + π) hr (by rwa [show γ + π - (ψ + π) = γ - ψ by ring]) (by rwa [Price.pos_flip, abs_neg])
    (by rw [Price.lvl_flip]; linarith) (by rw [Price.lvl_flip]; linarith)
  rw [mem_slab, Price.pos_flip, Price.lvl_flip, abs_neg] at h
  exact mem_slab.2 ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩

/-- The part of a closed disk off a line through its centre is compact. -/
theorem isCompact_off (x ν : ℝ²) (r u : ℝ) : IsCompact {z ∈ Metric.closedBall x r | u ≤ |(inner ℝ (z - x) ν : ℝ)|} := by
  have h1 : Continuous fun z : ℝ² => |(inner ℝ (z - x) ν : ℝ)| := by fun_prop
  exact (isCompact_closedBall x r).inter_right (isClosed_le continuous_const h1)

/-- Limits of the frames. -/
theorem tendsto_cos {ψ : ℕ → ℝ} {φ₀ : ℝ} (h : Tendsto (fun n => e (ψ n)) atTop (𝓝 (e φ₀))) (γ : ℝ) :
    Tendsto (fun n => Real.cos (γ - ψ n)) atTop (𝓝 (Real.cos (γ - φ₀))) := by
  have h1 : Tendsto (fun n => (inner ℝ (e γ) (e (ψ n)) : ℝ)) atTop (𝓝 (inner ℝ (e γ) (e φ₀))) := tendsto_const_nhds.inner h
  simpa only [inner_e_e] using h1

variable {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²}

/-- The corner of the box of length `r` round `z₀`. -/
def tcorner (z₀ : ℝ²) (ψ r : ℝ) : ℝ² := Price.pt z₀ ψ (-(r / 2)) (-(4 * r))

theorem mem_tbox {z₀ z : ℝ²} {ψ r y₁ y₂ : ℝ} (h : z ∈ boxPart (tcorner z₀ ψ r) ψ r y₁ y₂) : |pos z₀ ψ z| ≤ r / 2 ∧ y₁ - 4 * r ≤ lvl z₀ ψ z ∧ lvl z₀ ψ z < y₂ - 4 * r := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_box.1 h
  exact ⟨abs_le.2 ⟨h1, by linarith⟩, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
/-- **Small boxes along the sides are good.** -/
theorem good_tilted (hs : Box.SideFits) [IsFiniteMeasure μ] (hL : Box.Lim G R Y o tri μ) (K : Box.Classes G R Y o μ) {P L : K.ι} {x c : ℝ²} (hx : x ∈ G) (hc : c ≠ 0)
    {ψ xs : ℕ → ℝ} (hdP : Limit.Near R (K.dir P) ψ) (hdL : Limit.Near R (K.dir L) fun n => ψ n + π / 6 + xs n) (hflat : Dens.FlatAt μ x c)
    (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {γ : ℝ} (hν : ‖c‖⁻¹ • c = e (γ + π / 2)) (hφ : ∀ᶠ n in atTop, 1 / 2 ≤ Real.cos (γ - ψ n))
    {κ ϑ η₂ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, GoodBox κ ϑ η₂ η (xs n) (Y n) (tri n) (tcorner (o n + R n • x) (ψ n) (R n * ρ)) (ψ n) (R n * ρ) (8 * (R n * ρ)) := by
  obtain ⟨CP, hCP⟩ := hdP
  obtain ⟨CL, hCL⟩ := hdL
  have s1 := hs hL K P x c γ hx hc hν hflat hfP 5 1 5 η₂ (η₂ * κ ^ 2) (2 * η) (by norm_num) one_pos (by norm_num) hη₂ (by positivity) (by positivity)
  have s2 := Box.sideFits_below hs hL K L hx hc hν hflat hfL (l := 5) (a := 1) (c' := 5) (σ := η₂) (ε := η₂ * κ ^ 2) (η := 2 * η) (by norm_num) one_pos (by norm_num) hη₂
    (by positivity) (by positivity)
  have small : ∀ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ ≤ 2 * η := fun C => by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_le_const (by positivity))
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (8 * ρ) ⊆ G := by
    obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 8 by positivity)] with ρ hρ
    exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
  have s6 := ((hflat.off (1 / 8) (by norm_num)).comp (Price.tendsto_mul_nhdsGT (k := 8) (by norm_num))).eventually_lt_const (show 0 < ϑ / 16 by positivity)
  filter_upwards [s1, s2, small CP, small CL, s3, s6, self_mem_nhdsWithin] with ρ s1 s2 s4 s5 s3 s6 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d₁, t₁, f₁⟩ := s1
  obtain ⟨d₂, t₂, f₂⟩ := s2
  rw [Function.comp_apply, div_lt_iff₀ (by positivity), hν] at s6
  -- the part of the disk off the tangent
  let S : Set ℝ² := {z ∈ Metric.closedBall x (8 * ρ) | 1 / 8 * (8 * ρ) ≤ |(inner ℝ (z - x) (e (γ + π / 2)) : ℝ)|}
  have hSc : IsCompact S := isCompact_off _ _ _ _
  have hSm : μ.real S + ϑ / 2 * ρ ≤ ϑ * ρ := by
    have : μ.real S < ϑ / 16 * (8 * ρ) := s6
    linarith
  -- scaled slabs off the tangent lie in S
  have hslab : ∀ n, 0 < R n → ∀ z, z ∈ slab (o n + R n • x) γ (5 * (R n * ρ)) (1 * (R n * ρ)) (5 * (R n * ρ)) ∨
      z ∈ slab (o n + R n • x) γ (5 * (R n * ρ)) (-(5 * (R n * ρ))) (-(1 * (R n * ρ))) → |pos (o n + R n • x) (ψ n) z| ≤ R n * ρ / 2 →
      |lvl (o n + R n • x) (ψ n) z| ≤ 4 * (R n * ρ) → (R n)⁻¹ • (z - o n) ∈ S := by
    intro n hR z hz h0 h1
    have hr : 0 < R n * ρ := mul_pos hR hρ
    have e1 : lvl x γ ((R n)⁻¹ • (z - o n)) = (R n)⁻¹ * lvl (o n + R n • x) γ z := by
      rw [Price.lvl_scale hR.ne', inv_mul_cancel_left₀ hR.ne']
    refine ⟨?_, ?_⟩
    · rw [← Box.mem_disk hR, Box.disk, Metric.mem_closedBall]
      have h2 := Price.dist_le_pos_lvl (o n + R n • x) (ψ n) z (o n + R n • x)
      rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at h2
      linarith
    · change _ ≤ |lvl x γ ((R n)⁻¹ • (z - o n))|
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hR), le_inv_mul_iff₀ hR]
      rcases hz with hz | hz <;> rw [mem_slab] at hz
      · exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
      · exact le_abs.2 (Or.inr (by linarith [hz.2.2]))
  -- the two collars
  have hκr : ∀ r : ℝ, 0 < r → κ * r ≤ 1 / 100 * r := fun r hr => mul_le_mul_of_nonneg_right hκ1 hr.le
  have htop : ∀ n, 0 < R n → 1 / 2 ≤ Real.cos (γ - ψ n) →
      ∀ z ∈ boxPart (tcorner (o n + R n • x) (ψ n) (R n * ρ)) (ψ n) (R n * ρ) (8 * (R n * ρ) - κ * (R n * ρ)) (8 * (R n * ρ)),
      z ∈ slab (o n + R n • x) γ (5 * (R n * ρ)) (1 * (R n * ρ)) (5 * (R n * ρ)) ∧ |pos (o n + R n • x) (ψ n) z| ≤ R n * ρ / 2 ∧
      |lvl (o n + R n • x) (ψ n) z| ≤ 4 * (R n * ρ) := by
    intro n hR hco z hz
    have hr : 0 < R n * ρ := mul_pos hR hρ
    obtain ⟨a1, a3, a4⟩ := mem_tbox hz
    have := hκr _ hr
    exact ⟨slab_high hr hco a1 (by linarith) (by linarith), a1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hbot : ∀ n, 0 < R n → 1 / 2 ≤ Real.cos (γ - ψ n) → ∀ z ∈ boxPart (tcorner (o n + R n • x) (ψ n) (R n * ρ)) (ψ n) (R n * ρ) 0 (κ * (R n * ρ)),
      z ∈ slab (o n + R n • x) γ (5 * (R n * ρ)) (-(5 * (R n * ρ))) (-(1 * (R n * ρ))) ∧ |pos (o n + R n • x) (ψ n) z| ≤ R n * ρ / 2 ∧
      |lvl (o n + R n • x) (ψ n) z| ≤ 4 * (R n * ρ) := by
    intro n hR hco z hz
    have hr : 0 < R n * ρ := mul_pos hR hρ
    obtain ⟨a1, a3, a4⟩ := mem_tbox hz
    have := hκr _ hr
    exact ⟨slab_low hr hco a1 (by linarith) (by linarith), a1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hSG : S ⊆ G := (Set.sep_subset _ _).trans s3
  have m1 := hL.exIn_lt_compact hSc hSG (η := ϑ / 2 * ρ) (by positivity) ((hL.pos.and hφ).mono fun n hR z hz =>
    hslab n hR.1 z (Or.inl (htop n hR.1 hR.2 z hz).1) (htop n hR.1 hR.2 z hz).2.1 (htop n hR.1 hR.2 z hz).2.2)
  have m2 := hL.exIn_lt_compact hSc hSG (η := ϑ / 2 * ρ) (by positivity) ((hL.pos.and hφ).mono fun n hR z hz =>
    hslab n hR.1 z (Or.inr (hbot n hR.1 hR.2 z hz).1) (hbot n hR.1 hR.2 z hz).2.1 (hbot n hR.1 hR.2 z hz).2.2)
  filter_upwards [t₁, f₁, t₂, f₂, hCP, hCL, hL.clean x (8 * ρ) (by positivity) s3, hL.pos, m1, m2, hL.top.eventually_ge_atTop (10 / ρ), hφ] with
    n t₁ f₁ t₂ f₂ hP hQ hcl hR m1 m2 hbig hco
  obtain ⟨o₁, f₁⟩ := f₁
  obtain ⟨o₂, f₂⟩ := f₂
  rw [div_le_iff₀ hρ] at hbig
  have hr : 0 < R n * ρ := mul_pos hR hρ
  have hmass : (μ.real S + ϑ / 2 * ρ) * R n ≤ ϑ * (R n * ρ) := by
    have := mul_le_mul_of_nonneg_right hSm hR.le
    linarith
  have tilt : ∀ {u v w : ℝ}, u ≤ v + w → R n * ρ * v ≤ 2 * η → R n * w * ρ ≤ 2 * η → u ≤ 4 * η / (R n * ρ) := by
    intro u v w h1 h2 h3
    rw [le_div_iff₀ hr]
    have := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  have g1 := tilt (tiltDist_triangle (d₁ n) (K.dir P n) (ψ n)) t₁ ((mul_le_mul_of_nonneg_right hP hρ.le).trans s4)
  have g2 := tilt (tiltDist_triangle (d₂ n) (K.dir L n) (ψ n + π / 6 + xs n)) t₂ ((mul_le_mul_of_nonneg_right hQ hρ.le).trans s5)
  have r1 : R n * (5 * ρ) = 5 * (R n * ρ) := by ring
  have r2 : R n * (1 * ρ) = 1 * (R n * ρ) := by ring
  have r3 : R n * (-5 * ρ) = -(5 * (R n * ρ)) := by ring
  have r4 : R n * (-1 * ρ) = -(1 * (R n * ρ)) := by ring
  rw [r1, r2] at f₁
  rw [r1, r3, r4] at f₂
  refine ⟨?_, by linarith, ?_, m1.le.trans hmass, m2.le.trans hmass, ⟨d₁ n, o₁, g1, f₁.mono (fun z hz => (htop n hR hco z hz).1) le_rfl le_rfl⟩,
    ⟨d₂ n, o₂, g2, f₂.mono (fun z hz => (hbot n hR hco z hz).1) le_rfl le_rfl⟩⟩
  · have := hκr _ hr
    linarith
  · refine Box.cleanOn_mono hcl ?_
    have hsub : boxPart (tcorner (o n + R n • x) (ψ n) (R n * ρ)) (ψ n) (R n * ρ) 0 (8 * (R n * ρ)) ⊆ Metric.closedBall (o n + R n • x) (5 * (R n * ρ)) := by
      intro z hz
      obtain ⟨a1, a3, a4⟩ := mem_tbox hz
      rw [Metric.mem_closedBall]
      have b2 : |lvl (o n + R n • x) (ψ n) z| ≤ 4 * (R n * ρ) := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 := Price.dist_le_pos_lvl (o n + R n • x) (ψ n) z (o n + R n • x)
      rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at h2
      linarith
    refine (Metric.cthickening_subset_of_subset 10 hsub).trans ?_
    rw [cthickening_closedBall (by norm_num) (by positivity)]
    exact Metric.closedBall_subset_closedBall (by linarith)

/-- The points of a tall box along `ψ` round `x` are far off the line through `x` of the direction `γ`, or in a disk that is hardly larger than the line needs. -/
theorem box_off_or_near {x z : ℝ²} {ψ γ ρ t c₀ : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hc₀ : 1 / 2 ≤ c₀) (hc : 1 / 2 ≤ Real.cos (γ - ψ)) (hcc : 1 / (2 * Real.cos (γ - ψ)) ≤ 1 / (2 * c₀) + t)
    (h0 : |pos x ψ z| ≤ ρ / 2) (h1 : |lvl x ψ z| ≤ 4 * ρ) :
    z ∈ {z ∈ Metric.closedBall x (5 * ρ) | t * (5 * ρ) ≤ |(inner ℝ (z - x) (e (γ + π / 2)) : ℝ)|} ∪ Metric.closedBall x ((1 / (2 * c₀) + 16 * t) * ρ) := by
  by_cases h3 : t * (5 * ρ) ≤ |(inner ℝ (z - x) (e (γ + π / 2)) : ℝ)|
  · refine Or.inl ⟨?_, h3⟩
    rw [Metric.mem_closedBall]
    have h2 := Price.dist_le_pos_lvl x ψ z x
    rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at h2
    linarith
  · right
    have h3 : |lvl x γ z| < t * (5 * ρ) := not_le.1 h3
    have h4 := pos_frame x γ ψ z
    rw [show ψ - γ = -(γ - ψ) by ring, Real.cos_neg, Real.sin_neg] at h4
    have h8 : 0 < Real.cos (γ - ψ) := by linarith
    have h5 : |pos x γ z| * Real.cos (γ - ψ) ≤ ρ / 2 + t * (5 * ρ) := by
      have h6 : pos x γ z * Real.cos (γ - ψ) = pos x ψ z + lvl x γ z * Real.sin (γ - ψ) := by linarith
      rw [← abs_of_nonneg h8.le, ← abs_mul, h6]
      refine (abs_add_le _ _).trans (add_le_add h0 ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h3.le
    have h7 : |pos x γ z| ≤ 1 / (2 * Real.cos (γ - ψ)) * ρ + 10 * t * ρ := by
      have h9 : t * (5 * ρ) ≤ 10 * t * ρ * Real.cos (γ - ψ) := by nlinarith [mul_pos ht hρ]
      have h10 : (1 / (2 * Real.cos (γ - ψ)) * ρ + 10 * t * ρ) * Real.cos (γ - ψ) = ρ / 2 + 10 * t * ρ * Real.cos (γ - ψ) := by field_simp
      exact le_of_mul_le_mul_right (by rw [h10]; linarith) h8
    have h9 := Price.dist_le_pos_lvl x γ z x
    rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at h9
    rw [Metric.mem_closedBall]
    have h10 := mul_le_mul_of_nonneg_right hcc hρ.le
    linarith

/-- **The price of a boundary with a class along the sides above and a class near 30° below.** -/
theorem tilted_price (hs : Box.SideFits) {b : ℝ} (hb : Box.PairFloor b) [IsFiniteMeasure μ] (hL : Box.Lim G R Y o tri μ) (K : Box.Classes G R Y o μ) {P L : K.ι} (hPL : P ≠ L)
    {x c : ℝ²} (hx : x ∈ G) (hc : c ≠ 0) {ψ xs : ℕ → ℝ} {φ₀ : ℝ} (hψ : Tendsto (fun n => e (ψ n)) atTop (𝓝 (e φ₀))) (hdP : Limit.Near R (K.dir P) ψ)
    (hdL : Limit.Near R (K.dir L) fun n => ψ n + π / 6 + xs n) (hflat : Dens.FlatAt μ x c) (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c)
    {κ ϑ η₂ η B : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 < η) (hB : 0 ≤ B) (hBb : B ≤ 2 * b)
    (hsmall : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, ∀ a : ℝ², GoodBox κ ϑ η₂ η (xs n) (Y n) (tri n) a (ψ n) (R n * ρ) (8 * (R n * ρ)) →
      B * (R n * ρ) ≤ exIn (tri n) (boxPart a (ψ n) (R n * ρ) 0 (8 * (R n * ρ)))) : B * (inner ℝ c (e (φ₀ + π / 2)) : ℝ) ≤ 1 := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨γ', -, hγ'⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = γ' - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (γ + π / 2) := by rw [hγ', hγ, sub_add_cancel]
  have hc1 : (inner ℝ c (e (φ₀ + π / 2)) : ℝ) = ‖c‖ * Real.cos (γ - φ₀) := by
    have h1 : c = ‖c‖ • e (γ + π / 2) := by rw [← hν, smul_inv_smul₀ hc0.ne']
    conv_lhs => rw [h1]
    rw [real_inner_smul_left, inner_e_e]
    congr 2
    ring
  rw [hc1]
  rcases le_or_gt (Real.cos (γ - φ₀)) (1 / 2) with hlow | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : B * (‖c‖ * Real.cos (γ - φ₀)) ≤ B * (‖c‖ * (1 / 2)) := by gcongr
    have h3 : B * ‖c‖ ≤ 2 * b * ‖c‖ := mul_le_mul_of_nonneg_right hBb hc0.le
    linarith
  · set c₀ := Real.cos (γ - φ₀) with hc₀
    have hcos := tendsto_cos hψ γ
    have hco : ∀ᶠ n in atTop, 1 / 2 ≤ Real.cos (γ - ψ n) := (hcos.eventually_const_lt hbig).mono fun n h => h.le
    have key : ∀ t : ℝ, 0 < t → B ≤ 6 * t + (1 / ‖c‖ + t) * (2 * (1 / (2 * c₀) + 16 * t)) := by
      intro t ht
      set s := 1 / (2 * c₀) + 16 * t with hs'
      have hs0 : 0 < s := by positivity
      have h1 := ((hflat.off t ht).comp (Price.tendsto_mul_nhdsGT (k := 5) (by norm_num))).eventually_lt_const ht
      have h2 := (hflat.dens.comp (Price.tendsto_mul_nhdsGT hs0)).eventually_lt_const (show 1 / ‖c‖ < 1 / ‖c‖ + t by linarith)
      have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x ((5 + s) * ρ) ⊆ G := by
        obtain ⟨u, hu, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < u / (5 + s) by positivity)] with ρ hρ
        have h4 := (lt_div_iff₀ (by positivity)).1 hρ.2
        exact (Metric.closedBall_subset_ball (by linarith)).trans h1
      obtain ⟨ρ, h, h1, h2, h3, hρ⟩ := ((good_tilted hs hL K hx hc hdP hdL hflat hfL hfP hν hco hκ hκ1 hϑ hη₂ hη).and (h1.and (h2.and (h3.and self_mem_nhdsWithin)))).exists
      have hρ : 0 < ρ := hρ
      rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h1 h2
      rw [hν] at h1
      set S := {z ∈ Metric.closedBall x (5 * ρ) | t * (5 * ρ) ≤ |(inner ℝ (z - x) (e (γ + π / 2)) : ℝ)|} ∪ Metric.closedBall x (s * ρ) with hS
      have hSc : IsCompact S := (isCompact_off _ _ _ _).union (isCompact_closedBall _ _)
      have hSG : S ⊆ G := by
        refine (Set.union_subset ((Set.sep_subset _ _).trans (Metric.closedBall_subset_closedBall ?_)) (Metric.closedBall_subset_closedBall ?_)).trans h3 <;> nlinarith
      have hcc : ∀ᶠ n in atTop, 1 / (2 * Real.cos (γ - ψ n)) ≤ 1 / (2 * c₀) + t := by
        have h4 : Tendsto (fun n => 1 / (2 * Real.cos (γ - ψ n))) atTop (𝓝 (1 / (2 * c₀))) := by
          refine tendsto_const_nhds.div (hcos.const_mul 2) ?_
          linarith
        exact (h4.eventually_lt_const (show 1 / (2 * c₀) < 1 / (2 * c₀) + t by linarith)).mono fun n h => h.le
      have h5 := hL.exIn_lt_compact hSc hSG (η := t * ρ) (by positivity)
        (U := fun n => boxPart (tcorner (o n + R n • x) (ψ n) (R n * ρ)) (ψ n) (R n * ρ) 0 (8 * (R n * ρ))) (by
          filter_upwards [hL.pos, hco, hcc] with n hR g1 g2 z hz
          obtain ⟨a1, a3, a4⟩ := mem_tbox hz
          have a5 : |lvl (o n + R n • x) (ψ n) z| ≤ 4 * (R n * ρ) := abs_le.2 ⟨by linarith, by linarith⟩
          rw [Price.pos_scale hR.ne', abs_mul, abs_of_pos hR] at a1
          rw [Price.lvl_scale hR.ne', abs_mul, abs_of_pos hR] at a5
          refine box_off_or_near hρ ht hbig.le g1 g2 (le_of_mul_le_mul_left ?_ hR) (le_of_mul_le_mul_left ?_ hR) <;> linarith)
      obtain ⟨n, h4, h6, h7, hR⟩ := (h.and ((hsmall ρ hρ).and (h5.and hL.pos))).exists
      have h8 : B * ρ * R n ≤ (μ.real S + t * ρ) * R n := by
        have := (h6 _ h4).trans h7.le
        linarith
      have h9 := le_of_mul_le_mul_right h8 hR
      have h10 := measureReal_union_le (μ := μ) {z ∈ Metric.closedBall x (5 * ρ) | t * (5 * ρ) ≤ |(inner ℝ (z - x) (e (γ + π / 2)) : ℝ)|} (Metric.closedBall x (s * ρ))
      rw [← hS] at h10
      refine le_of_mul_le_mul_right ?_ hρ
      linarith
    have hlim : Tendsto (fun t : ℝ => 6 * t + (1 / ‖c‖ + t) * (2 * (1 / (2 * c₀) + 16 * t))) (𝓝[>] 0)
        (𝓝 (6 * 0 + (1 / ‖c‖ + 0) * (2 * (1 / (2 * c₀) + 16 * 0)))) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h1 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)
    have h2 : 6 * 0 + (1 / ‖c‖ + 0) * (2 * (1 / (2 * c₀) + 16 * 0)) = 1 / (‖c‖ * c₀) := by
      have : c₀ ≠ 0 := by linarith
      field_simp
      ring
    rw [h2, le_div_iff₀ (by positivity)] at h1
    exact h1

end

end RimThirty

end E99Hoop
