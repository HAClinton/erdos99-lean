import E99Hoop.RimThirty.Statement
import E99Hoop.Rim.Hull
import E99Hoop.Cut.Rows4
import E99Hoop.Interfaces.RimFacts

/-!
# A short run in the frame of its chord (Lean push HG)

* `exists_chord`: the chord of a run whose sides turn by at most `Δ ≤ 1/2`: its direction `β` lies between those of the first and the last side, its length is at least
  `N cos Δ`, and every corner of the run is within `NΔ` of it.
* `isRun`: the run in the form `IsRun` of `Interfaces/Prices.lean`, which `Rows.flat_of_run` takes.
* `rows_of_adm`: rows over a flat run, for a hoop whose triangles are admissible (no optimality; `Rows.rows_over_rim` asks for it).

Used: `Cut/Rows*.lean` (push HCUT), `Rim/Hull.lean` (push HFLAT), `Poly/` (push HPOLY).
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of `GAINR:RIM`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace RimThirty

open Rim

noncomputable section

variable {A : Finset ℝ²} (H : RimData A)

theorem c_cast (a : ℤ) (j : ℕ) : H.c (a + (j + 1 : ℕ)) = H.c (a + j + 1) := by
  congr 1
  push_cast
  ring

/-- The run as consecutive vertices of the hull. -/
theorem isRun (a : ℤ) (N : ℕ) : IsRun A (fun j : ℕ => H.c (a + j)) N := by
  refine ⟨fun j _ => H.c_mem _, fun j _ => ⟨?_, fun p hp => ?_⟩⟩
  · change dist (H.c (a + j)) (H.c (a + (j + 1 : ℕ))) = 1
    rw [c_cast, dist_comm, dist_eq_norm, H.c_step, norm_e]
  · change 0 ≤ cross (H.c (a + (j + 1 : ℕ)) - H.c (a + j)) (p - H.c (a + j))
    rw [c_cast, H.c_step]
    have h := H.side_normal (a + j) (left_mem_segment ℝ _ _) (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
    rw [← inner_J_left, J_e, real_inner_comm]
    rw [show H.α (a + j) - π / 2 = H.α (a + j) + π / 2 - π by ring, ← neg_neg (e (H.α (a + j) + π / 2 - π)), ← e_add_pi, sub_add_cancel, inner_neg_right] at h
    linarith

/-- A sum of unit steps with directions between `x` and `y`, measured along a direction in between. -/
theorem steps_along (a : ℤ) {β Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 2) (N : ℕ) (h : ∀ j : ℕ, j < N → |H.α (a + j) - β| ≤ Δ) :
    N * Real.cos Δ ≤ inner ℝ (H.c (a + N) - H.c a) (e β) ∧ |cross (e β) (H.c (a + N) - H.c a)| ≤ N * Δ := by
  have hpi := Real.pi_gt_three
  induction N with
  | zero => simp [cross]
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by omega)
    have h3 := h N (by omega)
    have e1 : H.c (a + (N + 1 : ℕ)) - H.c a = (H.c (a + N) - H.c a) + e (H.α (a + N)) := by
      rw [c_cast, ← H.c_step]
      abel
    rw [e1, inner_add_left, inner_e_e, cross_add_right, cross_e_e]
    push_cast
    constructor
    · have h4 : Real.cos Δ ≤ Real.cos (H.α (a + N) - β) := by
        rw [← Real.cos_abs (H.α (a + N) - β)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h3
      linarith
    · refine (abs_add_le _ _).trans ?_
      have h4 : |Real.sin (H.α (a + N) - β)| ≤ Δ := (abs_sin_le_self _).trans h3
      linarith

/-- **The chord of a run.** -/
theorem exists_chord (a : ℤ) {N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 4) (h : H.turn a N ≤ Δ) :
    ∃ d β : ℝ, 0 < d ∧ (N : ℝ) * Real.cos (2 * Δ) ≤ d ∧ H.c (a + N) - H.c a = d • e β ∧ |β - H.α a| ≤ 2 * Δ ∧
      ∀ j ≤ N, |cross (e β) (H.c (a + j) - H.c a)| ≤ N * (2 * Δ) := by
  have hpi := Real.pi_gt_three
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hα : ∀ j : ℕ, j < N → 0 ≤ H.α (a + j) - H.α a ∧ H.α (a + j) - H.α a ≤ Δ := fun j hj => by
    have m1 := H.α_mono.monotone (show a ≤ a + j by omega)
    have m2 := H.α_mono.monotone (show a + j ≤ a + N - 1 by omega)
    unfold RimData.turn at h
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := steps_along H a hΔ0 (by linarith) N fun j hj => abs_le.2 ⟨by linarith [(hα j hj).1], (hα j hj).2⟩
  set v := H.c (a + N) - H.c a with hv
  have hc0 : 1 / 2 < Real.cos Δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := Δ)
    nlinarith
  have hin : 0 < inner ℝ v (e (H.α a)) := lt_of_lt_of_le (by nlinarith) h1
  have hv0 : v ≠ 0 := by
    rintro h0
    rw [h0, inner_zero_left] at hin
    exact lt_irrefl _ hin
  have hd : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨β, hβ1, hβ2, hβ⟩ := exists_e_eq_Ico (u := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']) (H.α a - π)
  have hvβ : v = ‖v‖ • e β := by rw [← hβ, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  -- the angle of the chord
  have hcosβ : 0 < Real.cos (β - H.α a) := by
    rw [hvβ, real_inner_smul_left, inner_e_e] at hin
    exact pos_of_mul_pos_right hin hd.le
  have hsinβ : |Real.sin (β - H.α a)| * Real.cos Δ ≤ Δ := by
    have k1 : |‖v‖ * Real.sin (β - H.α a)| ≤ N * Δ := by
      have := h2
      rw [hvβ, cross_smul_right, cross_e_e] at this
      simpa [norm_smul, norm_e] using this
    have k2 : (N : ℝ) * Real.cos Δ ≤ ‖v‖ := h1.trans ((real_inner_le_norm _ _).trans (by rw [norm_e, mul_one]))
    rw [abs_mul, abs_of_pos hd] at k1
    have k3 := mul_le_mul_of_nonneg_right k2 (abs_nonneg (Real.sin (β - H.α a)))
    have k4 : (N : ℝ) * (|Real.sin (β - H.α a)| * Real.cos Δ) ≤ N * Δ := by linarith
    exact le_of_mul_le_mul_left k4 (by linarith)
  have hβα : |β - H.α a| ≤ 2 * Δ := by
    have k1 : |β - H.α a| < π / 2 := by
      by_contra hc
      rw [not_lt] at hc
      have k2 : |β - H.α a| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
      have k3 : Real.cos |β - H.α a| ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
      rw [Real.cos_abs] at k3
      linarith
    have k2 := Real.mul_le_sin (abs_nonneg (β - H.α a)) k1.le
    have k3 : Real.sin |β - H.α a| ≤ |Real.sin (β - H.α a)| := by
      rcases abs_cases (β - H.α a) with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k]
      · exact le_abs_self _
      · rw [Real.sin_neg]
        exact neg_le_abs _
    have k4 : 31 / 32 ≤ Real.cos Δ := by
      have := Real.one_sub_sq_div_two_le_cos (x := Δ)
      nlinarith
    have k5 : 5 / 8 ≤ 2 / π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    have k6 := mul_le_mul_of_nonneg_right k5 (abs_nonneg (β - H.α a))
    nlinarith [abs_nonneg (Real.sin (β - H.α a)), abs_nonneg (β - H.α a)]
  refine ⟨‖v‖, β, hd, ?_, hvβ, hβα, fun j hj => ?_⟩
  · have k1 : Real.cos (2 * Δ) ≤ Real.cos Δ := Real.cos_le_cos_of_nonneg_of_le_pi hΔ0 (by linarith) (by linarith)
    have k2 : (N : ℝ) * Real.cos Δ ≤ ‖v‖ := h1.trans ((real_inner_le_norm _ _).trans (by rw [norm_e, mul_one]))
    exact (mul_le_mul_of_nonneg_left k1 (by linarith)).trans k2
  · have k1 := (steps_along H a (Δ := 2 * Δ) (β := β) (by linarith) (by linarith) j fun i hi => ?_).2
    · refine k1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      exact_mod_cast hj
    · have k2 := abs_le.1 hβα
      -- both the chord and the side lie between the first and the last side, up to the bound above
      have k3 := hα i (by omega)
      have k4 : H.α a ≤ β := by
        by_contra hc
        rw [not_le] at hc
        have k5 : 0 ≤ cross (e (H.α a)) v := by
          have : ∀ m : ℕ, m ≤ N → 0 ≤ cross (e (H.α a)) (H.c (a + m) - H.c a) := by
            intro m
            induction m with
            | zero => intro _; simp [cross]
            | succ m ih =>
              intro hm
              have e1 : H.c (a + (m + 1 : ℕ)) - H.c a = (H.c (a + m) - H.c a) + e (H.α (a + m)) := by
                rw [c_cast, ← H.c_step]
                abel
              rw [e1, cross_add_right, cross_e_e]
              have k6 := hα m (by omega)
              have := Real.sin_nonneg_of_nonneg_of_le_pi k6.1 (by linarith)
              linarith [ih (by omega)]
          exact this N le_rfl
        rw [hvβ, cross_smul_right, cross_e_e] at k5
        have k6 := Real.sin_neg_of_neg_of_neg_pi_lt (x := β - H.α a) (by linarith) (by linarith)
        nlinarith
      rw [abs_le]
      constructor <;> linarith

/-- **Rows over a flat run**, for a hoop with admissible triangles. -/
theorem rows_of_adm {v : ℕ → ℝ²} {N J : ℕ} {β d δ : ℝ} (hr : IsRun A v N) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hd0 : 0 < d) (hv : v N - v 0 = d • e β)
    (hb : ∀ j ≤ N, |cross (e β) (v j - v 0)| ≤ δ ^ 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) :
    ∃ 𝒯', Rows.RimRows A H.tri (Rows.laid A (v N) (β + π) δ N J) 𝒯' (v N) (β + π) δ N J := by
  have hs := H.hoop.sep
  have hF := Rows.flat_of_run hs H.hoop.interior_nonempty hr hN hd0 hv hb hδ0.le (by linarith)
  have hcirc : ∀ T ∈ H.tri, ∃ (O : ℝ²) (r : ℝ), O ∈ hull A ∧ r ≤ 1 ∧ ∀ t ∈ T, dist t O = r := by
    intro T hT
    have hD := H.del.dtri hT
    obtain ⟨p, q, s, hpqs, h1⟩ := H.adm T hT
    obtain ⟨-, -, -, O, r, hr1, h2, h3, h4⟩ := h1
    have h5 : ∀ t ∈ T, dist t O = r := by
      intro t ht
      have ht' : t ∈ ({p, q, s} : Set ℝ²) := hpqs ▸ Finset.mem_coe.2 ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    refine ⟨O, r, hD.center_mem_of_short_sides hs (fun x hx => ?_) h5, hr1, h5⟩
    obtain ⟨i, hi⟩ := H.hoop.frontier_hull hx
    exact ⟨H.v i, H.hoop.mem i, H.v (i + 1), H.hoop.mem _, hi, (H.hoop.side i).le⟩
  refine hF.rimRows hδ0 hδ hJ H.del hcirc fun x hx => ?_
  have h1 : x ∈ ⋃ T ∈ H.tri, hull T := by rwa [H.del.cover]
  simp only [Set.mem_iUnion] at h1
  obtain ⟨T, hT, hxT⟩ := h1
  obtain ⟨O, r, -, hr1, h2⟩ := hcirc T hT
  -- some vertex of `T` lies on the far side of `x`, seen from the circumcentre
  by_contra hc
  push Not at hc
  have h3 : (T : Set ℝ²) ⊆ {y | (inner ℝ (y - x) (x - O) : ℝ) < 0} := by
    intro t ht
    have h4 := hc t ((H.del.triple T hT).1 ht)
    have h5 := h2 t ht
    have h6 : dist t O ^ 2 = dist x t ^ 2 + 2 * inner ℝ (t - x) (x - O) + ‖x - O‖ ^ 2 := by
      rw [dist_comm x t, dist_eq_norm, dist_eq_norm, show t - O = (t - x) + (x - O) by abel, norm_add_sq_real]
    have h7 : 1 < dist x t ^ 2 := by nlinarith
    have h8 : dist t O ^ 2 ≤ 1 := by
      rw [h5]
      have : 0 ≤ r := by rw [← h5]; exact dist_nonneg
      nlinarith
    change (inner ℝ (t - x) (x - O) : ℝ) < 0
    nlinarith [sq_nonneg ‖x - O‖]
  have h9 : Convex ℝ {y : ℝ² | (inner ℝ (y - x) (x - O) : ℝ) < 0} := by
    intro y hy z hz s t hs ht hst
    change (inner ℝ (s • y + t • z - x) (x - O) : ℝ) < 0
    have e1 : s • y + t • z - x = s • (y - x) + t • (z - x) := by
      obtain rfl : s = 1 - t := by linarith
      module
    rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hy' : (inner ℝ (y - x) (x - O) : ℝ) < 0 := hy
    have hz' : (inner ℝ (z - x) (x - O) : ℝ) < 0 := hz
    rcases hs.eq_or_lt with rfl | hs'
    · obtain rfl : t = 1 := by linarith
      linarith
    · nlinarith [mul_neg_of_pos_of_neg hs' hy', mul_nonpos_of_nonneg_of_nonpos ht hz'.le]
  have h10 : (inner ℝ (x - x) (x - O) : ℝ) < 0 := convexHull_min h3 h9 hxT
  rw [sub_self, inner_zero_left] at h10
  exact lt_irrefl _ h10

end

end RimThirty

end E99Hoop
