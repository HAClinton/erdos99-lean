import E99Hoop.Block.GeoDefs
import E99Hoop.Block.ExistsPre
import E99Hoop.Box.SmallBox
import E99Hoop.Price.ToLimit

/-!
# Disks round a rim point of the block (Lean push HG)

* `exIn_lt_rim`: the excess counted in a disk that may cross the rim is less than `(μ(disk) + η) √D` for large `n` (`Box.Lim.exIn_lt` for the rectangle `S.G' ι`; all triangles of the
  hoops are admissible).
* `ball_sub_rim`: small disks round a rim point lie in the rectangle.
* `collar_rim`: the slab under a rim point lies in the block, is light, and the class with the trace fills nearly all of it: what `Box.collarFits` asks for.

The three statements are those of push HBLK's helper file (`hblk/HELPERS2.md`, `Nr.*`), proved here so that this folder doesn't wait for them.
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of `GAINR:RIM`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace RimThirty

open Block

noncomputable section

variable {S : Runs} {ι : ℝ} {θ : ℕ → ℝ}

theorem exIn_lt_rim (B : Blk S ι θ) {y : ℝ²} {s η : ℝ} (hη : 0 < η) (hG : Metric.closedBall y s ⊆ S.G' ι) {U : ℕ → Set ℝ²}
    (hU : ∀ᶠ n in atTop, U n ⊆ Box.disk (S.R n) (S.o n) y s) : ∀ᶠ n in atTop, exIn (S.tri n) (U n) < (B.μ.real (Metric.closedBall y s) + η) * S.R n := by
  classical
  have hopen : IsOpen (S.G' ι) := Ex.isOpen_box S.φ 0 S.lam (-(3 * ι * S.lam)) 1
  obtain ⟨V, hSV, hV, hVlt⟩ := (Metric.closedBall y s).exists_isOpen_lt_add (μ := B.μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨f, hf, hfc, hfV, hf1, hf01⟩ := Box.Cl.exists_test (isCompact_closedBall y s) (hV.inter hopen) (Set.subset_inter hSV hG)
  have hint : ∫ x, f x ∂B.μ < B.μ.real (Metric.closedBall y s) + η := by
    have h1 : ∫ x, f x ∂B.μ ≤ B.μ.real V := by
      rw [← MeasureTheory.integral_indicator_one hV.measurableSet]
      refine integral_mono (hf.integrable_of_hasCompactSupport hfc) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun x => ?_
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx]
        exact (hf01 x).2
      · rw [Set.indicator_of_notMem hx]
        by_contra hcon
        exact hx (hfV (subset_tsupport f fun h0 => hcon h0.le)).1
    refine h1.trans_lt ?_
    have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).2 hVlt
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h2
  filter_upwards [hU, (B.weak f hf hfc (hfV.trans Set.inter_subset_right)).eventually_lt_const hint] with n h1 h2
  have hR : 0 < S.R n := Ex.R_pos S n
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h2
  refine lt_of_le_of_lt ?_ h2
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  split_ifs with hc
  · rw [hf1 _ ((Box.mem_disk hR).1 (h1 hc)), mul_one]
  · exact mul_nonneg ((S.H n).adm T hT).exF_nonneg (hf01 _).1

theorem ball_sub_rim {m : Measure ℝ²} {E : Set ℝ²} {x : ℝ²} (hx : RimPoint S ι m E x) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x ρ ⊆ S.G' ι := by
  obtain ⟨u, hu, h1⟩ := Metric.isOpen_iff.1 (show IsOpen (S.G' ι) from Ex.isOpen_box S.φ 0 S.lam (-(3 * ι * S.lam)) 1) x hx.mem
  filter_upwards [Ioo_mem_nhdsGT hu] with ρ hρ
  exact (Metric.closedBall_subset_ball hρ.2).trans h1

theorem collar_rim {m : Measure ℝ²} [IsFiniteMeasure m] {E : Set ℝ²} {x : ℝ²} (hx : RimPoint S ι m E x) {l a c ϑ : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c)
    (hϑ : 0 < ϑ) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ S.G ι ∧
      (m.restrict (S.G ι)).real (slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) \ E) ≤ l * (-a - -c) * ρ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = l + a + c := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hq : 0 < l * (c - a) / (4 * s ^ 2) := by
    have : 0 < c - a := by linarith
    positivity
  have h1 := (Price.tendsto_mul_nhdsGT hs0).eventually (ball_sub_rim hx)
  have h2 := (hx.thin.comp (Price.tendsto_mul_nhdsGT hs0)).eventually_lt_const (show 0 < ϑ / (2 * s) by positivity)
  have h3 := (hx.fills.comp (Price.tendsto_mul_nhdsGT (show 0 < 2 * s by positivity))).eventually_lt_const hq
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with ρ h1 h2 h3 hρ
  have hρ : 0 < ρ := hρ
  rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h2 h3
  have hball : slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ Metric.closedBall x (s * ρ) := fun z hz =>
    Price.mem_ball_of_slab hz (k := (c + a / 2) * ρ) (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) hρ.le) (le_of_eq (by rw [hs]; ring))
  have hG : slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ S.G ι := fun z hz => by
    refine ⟨?_, h1 (hball hz)⟩
    have k1 := (mem_slab.1 hz).2.2
    have k2 : lvl 0 S.φ z = lvl x S.φ z + lvl 0 S.φ x := by
      unfold lvl
      rw [← inner_add_left]
      congr 1
      abel
    have k3 : lvl 0 S.φ z < 0 := by
      rw [k2, hx.rim]
      have : 0 < a * ρ := mul_pos ha hρ
      linarith
    exact k3
  refine ⟨hG, ?_, ?_⟩
  · refine lt_of_le_of_lt (measureReal_mono hball (measure_ne_top _ _)) (h2.trans_le (le_of_eq ?_))
    field_simp
  · have hsub : slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) \ E ⊆ (S.G ι ∩ Metric.ball x (2 * s * ρ)) \ E := by
      refine Set.sdiff_subset_sdiff_left fun z hz => ?_
      have k1 : z ∈ slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) :=
        Price.slab_mono (mul_le_mul_of_nonneg_right (by linarith) hρ.le) (mul_le_mul_of_nonneg_right (by linarith) hρ.le) (mul_le_mul_of_nonneg_right (by linarith) hρ.le) hz
      have k2 : s * ρ < 2 * s * ρ := by
        have := mul_pos hs0 hρ
        linarith
      exact ⟨hG k1, Metric.closedBall_subset_ball k2 (hball k1)⟩
    have hfin : volume ((S.G ι ∩ Metric.ball x (2 * s * ρ)) \ E) ≠ ⊤ :=
      ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_right)).trans_lt measure_ball_lt_top).ne
    refine (measureReal_mono hsub hfin).trans (h3.le.trans (le_of_eq ?_))
    field_simp
    ring

end

end RimThirty

end E99Hoop
