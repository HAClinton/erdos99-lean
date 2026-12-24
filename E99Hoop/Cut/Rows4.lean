import E99Hoop.Cut.Rows3
import E99Hoop.Delaunay.Region
import E99Hoop.Poly.Triangulated

/-!
# Laying rows over the rim 4: the theorem (Lean push HCUT, repair G2 of referee sk293)

**`rows_over_rim`.** `A` is a bare hoop and a minimal optimum, `𝒯` a Delaunay triangulation of it, `v 0, …, v N` a run of its rim within `δ²` of its chord,
`δ ≤ 1/20`. Then `J` exact rows of one unit lattice, at the levels `i·√3/2 + δ` over the chord, can be laid over the run: `RimRows` holds for the
union `Y = laid A (v N) (β + π) δ N J` and some triangulation `𝒯'` of it. In words (positions along the chord, levels outwards from it):
* `sep`, `sub`: `Y` is 1-separated and holds `A`; `low`, `high`: nothing new at levels up to 1/2, nothing of `A` over `δ²`;
* `ext`, `del`, `old`: `𝒯'` is a Delaunay triangulation of `Y`, holds `𝒯`, and has no other triangle with centroid in the hull of `A`;
* `clean`: over the inner run (positions `5/2` to `N - 5/2`) the triangles from any depth `D - 3/2` up to 1/2 under the top row are admissible and cover;
* `excess`: over the inner run the excess grows by at most `2δN` (two triangles for each side, each of excess at most `δ`);
* `exTop`: over the first row there is no excess; `fit`: in the rows the lattice fits exactly, with misfit 0.
The only thing asked of the shape of `A` is `Box D`: the rectangle under the inner run from depth 1/2 to depth `D` lies in the hull. `box_of_run` gives it from a
point of the hull (the centre of the hoop) at depth `2DN` under the chord.

**Check against the two uses in GAIN30, section 6** (by hand; not in Lean). (F): the box over the chord from the level `-2ιℓ` to `2ιℓ`, in the frame
`φ = β + π`, with `D = 2ιℓ + 12` and `J` with `J·√3/2 ≥ 2ιℓ + 12`: `clean` is (G1), as 20 more sides at each end leave room for the margin 10 of `GoodBox.clean`;
`exTop` gives `exTop` of (G2), `RimRows.exIn_low` carries `exBot` over from `𝒯`; `fit` is `top` of (G3) with `θ = φ` and `tiltDist = 0`, `RimRows.fit_low` carries
(6.1) over for `bot`; `excess` gives `exIn 𝒯 box ≥ exIn 𝒯' box - 2δN`. (H) 1: the same for the run `Q_ρ`.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop.Rows

noncomputable section

/- ### Points by coordinates -/

theorem eq_of_coords {z₀ : ℝ²} {φ : ℝ} {a b : ℝ²} (h1 : pos z₀ φ a = pos z₀ φ b) (h2 : lvl z₀ φ a = lvl z₀ φ b) : a = b := by
  have h := dist_sq_pos_lvl z₀ φ a b
  rw [h1, h2, sub_self, sub_self] at h
  have : dist a b = 0 := by
    have h' : dist a b ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 h'
  exact dist_eq_zero.1 this

theorem pos_comb (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) {s t : ℝ} (h : s + t = 1) : pos z₀ φ (s • a + t • b) = s * pos z₀ φ a + t * pos z₀ φ b := by
  obtain rfl : s = 1 - t := by linarith
  simp only [pos, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem lvl_comb (z₀ : ℝ²) (φ : ℝ) (a b : ℝ²) {s t : ℝ} (h : s + t = 1) : lvl z₀ φ (s • a + t • b) = s * lvl z₀ φ a + t * lvl z₀ φ b := by
  obtain rfl : s = 1 - t := by linarith
  simp only [lvl, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The point with given position and level. -/
theorem exists_coords (z₀ : ℝ²) (φ x y : ℝ) : ∃ z, pos z₀ φ z = x ∧ lvl z₀ φ z = y := by
  refine ⟨z₀ + (x • e φ + y • e (φ + π / 2)), ?_, ?_⟩
  · rw [pos_add, pos_self, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e_e, inner_e_e, sub_self, add_sub_cancel_left,
      Real.cos_zero, Real.cos_pi_div_two]
    ring
  · rw [lvl_add, lvl_self, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e_e, inner_e_e, sub_self,
      show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_zero, Real.cos_pi_div_two]
    ring

/-- The centroid is an inner point. -/
theorem centroid_mem_interior {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) : centroid T ∈ interior (hull T) := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have hT : T = {a, b, c} := by
    ext t
    rw [h.mem_iff]
    simp
  have e : centroid T = (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c := by
    rw [centroid, hT, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, smul_add, smul_add,
      add_assoc]
  have h1 := h.2
  rw [hull, h.mem_int, e, ori_comb3 _ _ _ _ _ (by norm_num), ori_comb3 _ _ _ _ _ (by norm_num), ori_comb3 _ _ _ _ _ (by norm_num)]
  simp only [ori_left, ori_right, mul_zero, zero_add, add_zero]
  rw [ori_rotate a b c, ori_rotate' a b c]
  have h2 : 0 < 1 / 3 * ori a b c := mul_pos (by norm_num) h1
  exact ⟨h2, h2, h2⟩

/-- A triangle whose centroid lies in another one of the same triangulation is that one. -/
theorem _root_.E99Hoop.IsDelaunay.eq_of_centroid {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay Y 𝒯) {S T : Finset ℝ²} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯)
    (h : centroid T ∈ hull S) : T = S := by
  obtain ⟨a, b, c, h1⟩ := hd.exists_triOf hT
  exact hd.eq_of_inter hT hS (interior_inter_of_mem (convex_convexHull ℝ _) (hd.triple S hS).2.2 (centroid_mem_interior h1) h)

namespace Flat

variable {A : Finset ℝ²} {w : ℕ → ℝ²} {N J : ℕ} {φ δ : ℝ} {𝒯 𝒯' : Finset (Finset ℝ²)}

open Classical in
/-- The two new triangles for each side. -/
def news (w : ℕ → ℝ²) (φ δ : ℝ) (N : ℕ) : Finset (Finset ℝ²) :=
  ((Finset.range N).image fun j => tri3 (w j) (w (j + 1)) (rowPt (w 0) φ δ j 1)) ∪
    (Finset.range N).image fun j => tri3 (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1))

theorem card_news : (news w φ δ N).card ≤ 2 * N := by
  classical
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.range N) (f := fun j => tri3 (w j) (w (j + 1)) (rowPt (w 0) φ δ j 1))
  have h2 := Finset.card_image_le (s := Finset.range N) (f := fun j => tri3 (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1)))
  rw [Finset.card_range] at h1 h2
  omega

/-- The side of the run over or under a point. -/
theorem exists_side (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {X : ℝ} (h1 : 3 / 2 ≤ X) (h2 : X ≤ N - 3 / 2) :
    ∃ j : ℕ, 1 ≤ j ∧ j + 1 < N ∧ pos (w 0) φ (w j) ≤ X ∧ X ≤ pos (w 0) φ (w (j + 1)) := by
  classical
  have hex : ∃ k, k ≤ N ∧ X ≤ pos (w 0) φ (w k) := ⟨N, le_rfl, by
    have := abs_le.1 (h.num hδ0 hδ le_rfl).1
    linarith⟩
  obtain ⟨hk, hkX⟩ := Nat.find_spec hex
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  generalize Nat.find hex = k at hk hkX hmin
  have a1 := abs_le.1 (h.num hδ0 hδ hk).1
  have hk1 : 1 < k := by
    have : (1 : ℝ) < k := by linarith
    exact_mod_cast this
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : pos (w 0) φ (w j) < X := by
    by_contra hc
    exact hmin j (by omega) ⟨by omega, not_lt.1 hc⟩
  have a2 := abs_le.1 (h.num hδ0 hδ (show j ≤ N by omega)).1
  refine ⟨j, by omega, ?_, hj.le, hkX⟩
  have : (j : ℝ) + 1 < N := by linarith
  exact_mod_cast this

/-- The rectangle under the inner run, from depth 1/2 to depth `D`, lies in the hull. -/
def Box (A : Finset ℝ²) (z₀ : ℝ²) (φ : ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ z, 1 ≤ pos z₀ φ z → pos z₀ φ z ≤ N - 1 → -D ≤ lvl z₀ φ z → lvl z₀ φ z ≤ -(1 / 2) → z ∈ hull A

/-- What lies over the rectangle and under a side belongs to the hull. -/
theorem mem_hull_of_under (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {D : ℝ} (hD : 1 / 2 ≤ D) (hB : Box A (w 0) φ N D) {j : ℕ} (hj : j < N)
    {z : ℝ²} (h1 : 1 ≤ pos (w 0) φ z) (h2 : pos (w 0) φ z ≤ N - 1) (h3 : -D ≤ lvl (w 0) φ z) (hl : pos (w 0) φ (w j) ≤ pos (w 0) φ z)
    (hr : pos (w 0) φ z ≤ pos (w 0) φ (w (j + 1))) (ho : ori (w j) (w (j + 1)) z ≤ 0) : z ∈ hull A := by
  rcases le_total (lvl (w 0) φ z) (-(1 / 2)) with h4 | h4
  · exact hB z h1 h2 h3 h4
  obtain ⟨x1, y1⟩ := h.num hδ0 hδ hj.le
  obtain ⟨x2, y2⟩ := h.num hδ0 hδ (show j + 1 ≤ N from hj)
  rw [abs_le] at x1 x2 y1 y2
  push_cast at x2
  rw [ori_pos_lvl (w 0) φ] at ho
  obtain ⟨z', p1, l1⟩ := exists_coords (w 0) φ (pos (w 0) φ z) (-(1 / 2))
  have hz' : z' ∈ hull A := hB z' (by rw [p1]; exact h1) (by rw [p1]; exact h2) (by rw [l1]; linarith) (by rw [l1])
  have hx : 0 < pos (w 0) φ (w (j + 1)) - pos (w 0) φ (w j) := by linarith
  set t := (pos (w 0) φ z - pos (w 0) φ (w j)) / (pos (w 0) φ (w (j + 1)) - pos (w 0) φ (w j)) with ht'
  have t0 : 0 ≤ t := div_nonneg (by linarith) hx.le
  have t1 : t ≤ 1 := (div_le_one hx).2 (by linarith)
  have te : t * (pos (w 0) φ (w (j + 1)) - pos (w 0) φ (w j)) = pos (w 0) φ z - pos (w 0) φ (w j) := div_mul_cancel₀ _ hx.ne'
  set q := (1 - t) • w j + t • w (j + 1) with hq
  have hqA : q ∈ hull A := (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem j hj.le)))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem (j + 1) hj))) (by linarith) t0 (by ring)
  have qp : pos (w 0) φ q = pos (w 0) φ z := by
    rw [hq, pos_comb _ _ _ _ (by ring)]
    linarith
  have ql : lvl (w 0) φ q = lvl (w 0) φ (w j) + t * (lvl (w 0) φ (w (j + 1)) - lvl (w 0) φ (w j)) := by
    rw [hq, lvl_comb _ _ _ _ (by ring)]
    ring
  have hle : lvl (w 0) φ z ≤ lvl (w 0) φ q := by
    rw [ql]
    refine le_of_mul_le_mul_left ?_ hx
    have : (pos (w 0) φ (w (j + 1)) - pos (w 0) φ (w j)) * (t * (lvl (w 0) φ (w (j + 1)) - lvl (w 0) φ (w j))) =
        (pos (w 0) φ z - pos (w 0) φ (w j)) * (lvl (w 0) φ (w (j + 1)) - lvl (w 0) φ (w j)) := by
      rw [← te]
      ring
    linarith
  have hpos : 0 < lvl (w 0) φ q + 1 / 2 := by
    have : 0 ≤ (1 - t) * (lvl (w 0) φ (w j) + 1 / 400) + t * (lvl (w 0) φ (w (j + 1)) + 1 / 400) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg t0 (by linarith))
    rw [ql]
    linarith
  set s := (lvl (w 0) φ z + 1 / 2) / (lvl (w 0) φ q + 1 / 2) with hs'
  have s0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
  have s1 : s ≤ 1 := (div_le_one hpos).2 (by linarith)
  have se : s * (lvl (w 0) φ q + 1 / 2) = lvl (w 0) φ z + 1 / 2 := div_mul_cancel₀ _ hpos.ne'
  have : z = (1 - s) • z' + s • q := by
    refine eq_of_coords (z₀ := w 0) (φ := φ) ?_ ?_
    · rw [pos_comb _ _ _ _ (by ring), p1, qp]
      ring
    · rw [lvl_comb _ _ _ _ (by ring), l1]
      linarith
  rw [this]
  exact (convex_convexHull ℝ _) hz' hqA (by linarith) s0 (by ring)

/-- **The strip between the rim and row 1** is covered by the two triangles for each side. -/
theorem strip_mem (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯') {j : ℕ} (hj0 : 1 ≤ j)
    (hj : j + 1 < N) {z : ℝ²} (hl : pos (w 0) φ (w j) ≤ pos (w 0) φ z) (hr : pos (w 0) φ z ≤ pos (w 0) φ (w (j + 1)))
    (ho : 0 < ori (w j) (w (j + 1)) z) (hz : lvl (w 0) φ z ≤ ht + δ) : ∃ S ∈ 𝒯', z ∈ hull S ∧ S ∈ news w φ δ N ∧ exF S ≤ δ := by
  classical
  obtain ⟨x1, y1⟩ := h.num hδ0 hδ (show j ≤ N by omega)
  obtain ⟨x2, y2⟩ := h.num hδ0 hδ (show j + 1 ≤ N by omega)
  rw [abs_le] at x1 x2 y1 y2
  push_cast at x2
  have hh1 := ht_gt
  by_cases c1 : ori (w (j + 1)) (rowPt (w 0) φ δ j 1) z < 0
  · obtain ⟨k1, k2, k3⟩ := h.downTri_mem hδ0 hδ hJ hd hj
    refine ⟨_, k2, ((tri3_triOf k1).mem_hull).2 ⟨?_, ?_, ?_⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩), k3⟩
    · rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
      push_cast
      linarith
    · rw [ori_swap]
      linarith
    · rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt] at c1 ⊢
      push_cast at c1 ⊢
      have q1 : 0 ≤ (ht + δ - lvl (w 0) φ (w (j + 1))) * (pos (w 0) φ (w (j + 1)) - pos (w 0) φ z) := mul_nonneg (by linarith) (by linarith)
      have q2 : 0 < (pos (w 0) φ (w (j + 1)) - j - 1 / 2) * (lvl (w 0) φ z - lvl (w 0) φ (w (j + 1))) := by linarith
      have q3 := (mul_pos_iff_of_pos_left (by linarith)).1 q2
      have q4 : 0 ≤ (j + 3 / 2 - pos (w 0) φ (w (j + 1))) * (lvl (w 0) φ z - lvl (w 0) φ (w (j + 1))) := mul_nonneg (by linarith) q3.le
      linarith
  rw [not_lt] at c1
  by_cases c2 : ori (rowPt (w 0) φ δ j 1) (w j) z < 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k1, k2, k3⟩ := h.downTri_mem hδ0 hδ hJ hd (j := i) (by omega)
    push_cast at x1
    refine ⟨_, k2, ((tri3_triOf k1).mem_hull).2 ⟨?_, ?_, ?_⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩), k3⟩
    · rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
      push_cast
      linarith
    · rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt] at c2 ⊢
      push_cast at c2 ⊢
      have q1 : 0 ≤ (ht + δ - lvl (w 0) φ (w (i + 1))) * (pos (w 0) φ z - pos (w 0) φ (w (i + 1))) := mul_nonneg (by linarith) (by linarith)
      have q2 : 0 < (i + 3 / 2 - pos (w 0) φ (w (i + 1))) * (lvl (w 0) φ z - lvl (w 0) φ (w (i + 1))) := by linarith
      have q3 := (mul_pos_iff_of_pos_left (by linarith)).1 q2
      have q4 : 0 ≤ (pos (w 0) φ (w (i + 1)) - i - 1 / 2) * (lvl (w 0) φ z - lvl (w 0) φ (w (i + 1))) := mul_nonneg (by linarith) q3.le
      linarith
    · rw [ori_swap]
      linarith
  rw [not_lt] at c2
  obtain ⟨k2, k3⟩ := h.upTri_mem hδ0 hδ hJ hd (show j < N by omega)
  exact ⟨_, k2, ((tri3_triOf (h.ori_up hδ0 hδ (show j < N by omega)).1).mem_hull).2 ⟨ho.le, c1, c2⟩,
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩), k3⟩

/-- **Between the rows** the unit triangles cover. -/
theorem rows_mem (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯') {z : ℝ²}
    (h1 : 3 / 2 ≤ pos (w 0) φ z) (h2 : pos (w 0) φ z ≤ N - 3 / 2) (h3 : ht + δ ≤ lvl (w 0) φ z) (h4 : lvl (w 0) φ z < J * ht + δ) :
    ∃ S ∈ 𝒯', z ∈ hull S ∧ exF S = 0 := by
  have hp := ht_pos
  set t := (lvl (w 0) φ z - δ) / ht with ht'
  have hY : lvl (w 0) φ z = t * ht + δ := by rw [ht', div_mul_cancel₀ _ hp.ne']; ring
  have t1 : 1 ≤ t := by rw [ht', le_div_iff₀ hp]; linarith
  have t2 : t < J := by rw [ht', div_lt_iff₀ hp]; linarith
  set i := ⌊t⌋ with hi
  have i1 : 1 ≤ i := Int.le_floor.2 (by exact_mod_cast t1)
  have i2 : i + 1 ≤ J := by
    have : i < J := Int.floor_lt.2 (by exact_mod_cast t2)
    omega
  have g0 := Int.floor_le t
  have g1 := Int.lt_floor_add_one t
  rw [← hi] at g0 g1
  set al := pos (w 0) φ z - t / 2 with hal
  set a := ⌊al⌋ with ha
  have f0 := Int.floor_le al
  have f1 := Int.lt_floor_add_one al
  rw [← ha] at f0 f1
  have b1 : 0 ≤ 2 * a + i := by
    have : (-1 : ℝ) < 2 * a + i := by linarith
    have : -1 < 2 * a + i := by exact_mod_cast this
    omega
  have b2 : 2 * a + i + 3 ≤ 2 * N := by
    have : (2 : ℝ) * a + i + 3 ≤ 2 * N := by linarith
    exact_mod_cast this
  have hX : pos (w 0) φ z = al + t / 2 := by rw [hal]; ring
  rcases le_total ((al - a) + (t - i)) 1 with hc | hc
  · obtain ⟨k1, k2, k3⟩ := h.latUp_mem hδ0 hδ hd i1 i2 b1 (by omega)
    refine ⟨_, k2, ((tri3_triOf k1).mem_hull).2 ⟨?_, ?_, ?_⟩, k3⟩ <;>
      rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt, hX, hY] <;> push_cast
    · have := mul_nonneg hp.le (sub_nonneg.2 g0)
      linarith
    · have := mul_nonneg hp.le (sub_nonneg.2 hc)
      linarith
    · have := mul_nonneg hp.le (sub_nonneg.2 f0)
      linarith
  · obtain ⟨k1, k2, k3⟩ := h.latDown_mem hδ0 hδ hd i1 i2 (by omega) b2
    refine ⟨_, k2, ((tri3_triOf k1).mem_hull).2 ⟨?_, ?_, ?_⟩, k3⟩ <;>
      rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt, hX, hY] <;> push_cast
    · have := mul_nonneg hp.le (sub_nonneg.2 g1.le)
      linarith
    · have := mul_nonneg hp.le (sub_nonneg.2 hc)
      linarith
    · have := mul_nonneg hp.le (sub_nonneg.2 f1.le)
      linarith

/-- A triangle with centroid in the hull of `A` is an old one. -/
theorem old_of_centroid (hdA : IsDelaunay A 𝒯) {Y : Finset ℝ²} (hd : IsDelaunay Y 𝒯') (hsub : 𝒯 ⊆ 𝒯') {T : Finset ℝ²} (hT : T ∈ 𝒯')
    (hc : centroid T ∈ hull A) : T ∈ 𝒯 := by
  obtain ⟨S, hS, hzS⟩ := hdA.exists_mem hc
  rwa [hd.eq_of_centroid (hsub hS) hT hzS]

/-- **Which triangles lie over the inner run.** -/
theorem tri_cases (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) (hdA : IsDelaunay A 𝒯) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯')
    (hsub : 𝒯 ⊆ 𝒯') {D : ℝ} (hD : 1 / 2 ≤ D) (hB : Box A (w 0) φ N D) {T : Finset ℝ²} (hT : T ∈ 𝒯') (h1 : 3 / 2 ≤ pos (w 0) φ (centroid T))
    (h2 : pos (w 0) φ (centroid T) ≤ N - 3 / 2) (h3 : -D ≤ lvl (w 0) φ (centroid T)) (h4 : lvl (w 0) φ (centroid T) < J * ht + δ) :
    T ∈ 𝒯 ∨ (T ∈ news w φ δ N ∧ exF T ≤ δ) ∨ exF T = 0 := by
  rcases le_total (ht + δ) (lvl (w 0) φ (centroid T)) with hl | hl
  · obtain ⟨S, hS, hzS, he⟩ := h.rows_mem hδ0 hδ hd h1 h2 hl h4
    rw [hd.eq_of_centroid hS hT hzS]
    exact Or.inr (Or.inr he)
  · obtain ⟨j, hj0, hj, hjl, hjr⟩ := h.exists_side hδ0 hδ h1 h2
    rcases le_or_gt (ori (w j) (w (j + 1)) (centroid T)) 0 with ho | ho
    · exact Or.inl (old_of_centroid hdA hd hsub hT
        (h.mem_hull_of_under hδ0 hδ hD hB (by omega) (by linarith) (by linarith) h3 hjl hjr ho))
    · obtain ⟨S, hS, hzS, hn, he⟩ := h.strip_mem hδ0 hδ hJ hd hj0 hj hjl hjr ho hl
      rw [hd.eq_of_centroid hS hT hzS]
      exact Or.inr (Or.inl ⟨hn, he⟩)

/-- **(iii) The excess grows by at most `2δN`.** -/
theorem excess_le (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) (hdA : IsDelaunay A 𝒯) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯')
    (hsub : 𝒯 ⊆ 𝒯') {D : ℝ} (hD : 1 / 2 ≤ D) (hB : Box A (w 0) φ N D) {U : Set ℝ²}
    (hU : ∀ z ∈ U, 3 / 2 ≤ pos (w 0) φ z ∧ pos (w 0) φ z ≤ N - 3 / 2 ∧ -D ≤ lvl (w 0) φ z ∧ lvl (w 0) φ z < J * ht + δ) :
    exIn 𝒯' U ≤ exIn 𝒯 U + 2 * δ * N := by
  classical
  unfold exIn
  have hsub' : (𝒯.filter fun T => centroid T ∈ U) ⊆ 𝒯'.filter fun T => centroid T ∈ U := Finset.filter_subset_filter _ hsub
  rw [← Finset.sum_sdiff hsub', add_comm]
  refine add_le_add le_rfl ?_
  set R := (𝒯'.filter fun T => centroid T ∈ U) \ 𝒯.filter fun T => centroid T ∈ U with hR
  have hcase : ∀ T ∈ R, (T ∈ news w φ δ N ∧ exF T ≤ δ) ∨ exF T = 0 := by
    intro T hT
    rw [hR, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hT
    obtain ⟨⟨hT', hTU⟩, hn⟩ := hT
    obtain ⟨u1, u2, u3, u4⟩ := hU _ hTU
    exact (h.tri_cases hδ0 hδ hJ hdA hd hsub hD hB hT' u1 u2 u3 u4).resolve_left fun hc => hn ⟨hc, hTU⟩
  calc ∑ T ∈ R, exF T = ∑ T ∈ R with exF T ≠ 0, exF T := (Finset.sum_filter_ne_zero _).symm
    _ ≤ (R.filter fun T => exF T ≠ 0).card • δ := by
        refine Finset.sum_le_card_nsmul _ _ _ fun T hT => ?_
        rw [Finset.mem_filter] at hT
        exact ((hcase T hT.1).resolve_right hT.2).2
    _ ≤ 2 * δ * N := by
        rw [nsmul_eq_mul]
        have h5 : (R.filter fun T => exF T ≠ 0).card ≤ 2 * N := by
          refine (Finset.card_le_card fun T hT => ?_).trans (card_news (w := w) (φ := φ) (δ := δ))
          rw [Finset.mem_filter] at hT
          exact ((hcase T hT.1).resolve_right hT.2).1
        have h6 : ((R.filter fun T => exF T ≠ 0).card : ℝ) ≤ 2 * N := by exact_mod_cast h5
        have := mul_le_mul_of_nonneg_right h6 hδ0.le
        linarith

/-- **(iii) Over the first row there is no excess.** -/
theorem excess_top (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯') {U : Set ℝ²}
    (hU : ∀ z ∈ U, 3 / 2 ≤ pos (w 0) φ z ∧ pos (w 0) φ z ≤ N - 3 / 2 ∧ ht + δ ≤ lvl (w 0) φ z ∧ lvl (w 0) φ z < J * ht + δ) : exIn 𝒯' U = 0 := by
  classical
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [Finset.mem_filter] at hT
  obtain ⟨u1, u2, u3, u4⟩ := hU _ hT.2
  obtain ⟨S, hS, hzS, he⟩ := h.rows_mem hδ0 hδ hd u1 u2 u3 u4
  rwa [hd.eq_of_centroid hS hT.1 hzS]

/-- **(iii) Over the inner run the triangulation is clean.** -/
theorem clean_laid (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) (hcov : ∀ x ∈ hull A, ∃ y ∈ A, dist x y ≤ 1)
    (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯') {D : ℝ} (hB : Box A (w 0) φ N D) :
    CleanOn 𝒯' {z | 5 / 2 ≤ pos (w 0) φ z ∧ pos (w 0) φ z ≤ N - 5 / 2 ∧ -D + 3 / 2 ≤ lvl (w 0) φ z ∧ lvl (w 0) φ z ≤ J * ht + δ - 1 / 2} := by
  have key : ∀ z, 5 / 2 ≤ pos (w 0) φ z → pos (w 0) φ z ≤ N - 5 / 2 → -D + 3 / 2 ≤ lvl (w 0) φ z → lvl (w 0) φ z ≤ J * ht + δ - 1 / 2 →
      ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ laid A (w 0) φ δ N J, dist x y ≤ 1 := by
    intro z h1 h2 h3 h4 x hx
    have p := abs_le.1 ((abs_pos_sub_le (w 0) φ x z).trans hx)
    have l := abs_le.1 ((abs_lvl_sub_le (w 0) φ x z).trans hx)
    rcases le_total (lvl (w 0) φ x) (-(1 / 2)) with hl | hl
    · obtain ⟨y, hy, hdy⟩ := hcov x (hB x (by linarith) (by linarith) (by linarith) hl)
      exact ⟨y, subset_laid _ _ _ _ _ _ hy, hdy⟩
    · exact h.cover_laid hδ0 hδ hJ (by linarith) (by linarith) hl (by linarith)
  constructor
  · rintro T hT ⟨z, hzT, h1, h2, h3, h4⟩
    obtain ⟨a, b, c, hT0⟩ := hd.exists_triOf hT
    obtain ⟨O, r, -, hO⟩ := hT0.circum
    exact (hd.dtri hT).admissible (h.sep_laid hδ0 hδ) hO ((hd.dtri hT).radius_le_one_of_cover hO hzT (key z h1 h2 h3 h4))
  · rintro z ⟨h1, h2, h3, h4⟩
    rw [hd.cover]
    exact closedBall_subset_hull_of_cover (key z h1 h2 h3 h4) (Metric.mem_closedBall_self (by norm_num))

end Flat

/-- **Rows laid over a run of the rim:** what the uses (F) and (H) 1 of GAIN30, section 6, need. Positions and levels are measured from `z₀` in the direction
`e φ` and across it. See the head of the file. -/
structure RimRows (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (Y : Finset ℝ²) (𝒯' : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ δ : ℝ) (N J : ℕ) : Prop where
  sep : Sep (Y : Set ℝ²)
  sub : A ⊆ Y
  low : ∀ y ∈ Y, lvl z₀ φ y ≤ 1 / 2 → y ∈ A
  high : ∀ y ∈ A, lvl z₀ φ y ≤ δ ^ 2
  ext : 𝒯 ⊆ 𝒯'
  del : IsDelaunay Y 𝒯'
  old : ∀ T ∈ 𝒯', centroid T ∈ hull A → T ∈ 𝒯
  clean : ∀ D : ℝ, Flat.Box A z₀ φ N D →
    CleanOn 𝒯' {z | 5 / 2 ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ N - 5 / 2 ∧ -D + 3 / 2 ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ J * (√3 / 2) + δ - 1 / 2}
  excess : ∀ D : ℝ, 1 / 2 ≤ D → Flat.Box A z₀ φ N D → ∀ U : Set ℝ²,
    (∀ z ∈ U, 3 / 2 ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ N - 3 / 2 ∧ -D ≤ lvl z₀ φ z ∧ lvl z₀ φ z < J * (√3 / 2) + δ) → exIn 𝒯' U ≤ exIn 𝒯 U + 2 * δ * N
  exTop : ∀ U : Set ℝ²,
    (∀ z ∈ U, 3 / 2 ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ N - 3 / 2 ∧ √3 / 2 + δ ≤ lvl z₀ φ z ∧ lvl z₀ φ z < J * (√3 / 2) + δ) → exIn 𝒯' U = 0
  fit : ∀ U : Set ℝ², (∀ z ∈ U, 0 ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ N ∧ 1 / 2 ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ J * (√3 / 2) + δ) →
    Fits (unitLattice φ (z₀ + δ • e (φ + π / 2))) Y U 0 0

/-- In a part of the hull of `A` the excess doesn't change (the lower collar of the box, (G2)). -/
theorem RimRows.exIn_low {A Y : Finset ℝ²} {𝒯 𝒯' : Finset (Finset ℝ²)} {z₀ : ℝ²} {φ δ : ℝ} {N J : ℕ} (h : RimRows A 𝒯 Y 𝒯' z₀ φ δ N J)
    {U : Set ℝ²} (hU : U ⊆ hull A) : exIn 𝒯' U = exIn 𝒯 U := by
  classical
  unfold exIn
  refine Finset.sum_congr (Finset.ext fun T => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h.old T h1 (hU h2), h2⟩, fun ⟨h1, h2⟩ => ⟨h.ext h1, h2⟩⟩

/-- Below level 1/2 a lattice fits `Y` as it fits `A` (the lower collar of the box, (G3)). -/
theorem RimRows.fit_low {A Y : Finset ℝ²} {𝒯 𝒯' : Finset (Finset ℝ²)} {z₀ : ℝ²} {φ δ : ℝ} {N J : ℕ} (h : RimRows A 𝒯 Y 𝒯' z₀ φ δ N J)
    {U L : Set ℝ²} {σ m : ℝ} (hU : ∀ z ∈ U, lvl z₀ φ z ≤ 1 / 2) (hL : Fits L A U σ m) : Fits L Y U σ m := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := hL
  refine ⟨B, B', h1, h2, fun y hy hB => h3 y ⟨h.low y hy.1 (hU y hy.2), hy.2⟩ hB, fun x hx hB => ?_⟩
  obtain ⟨y, hy, hd⟩ := h4 x hx hB
  exact ⟨y, h.sub hy, hd⟩

/-- **The rows over a flat run,** for any set with the three properties of a hoop that are used: circumcentres in the hull, circumradii at most 1, the hull
within 1 of the set. -/
theorem Flat.rimRows {A : Finset ℝ²} {w : ℕ → ℝ²} {N J : ℕ} {φ δ : ℝ} {𝒯 : Finset (Finset ℝ²)} (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20)
    (hJ : 1 ≤ J) (hd : IsDelaunay A 𝒯) (hc : ∀ T ∈ 𝒯, ∃ (O : ℝ²) (r : ℝ), O ∈ hull A ∧ r ≤ 1 ∧ ∀ t ∈ T, dist t O = r)
    (hcov : ∀ x ∈ hull A, ∃ y ∈ A, dist x y ≤ 1) : ∃ 𝒯', RimRows A 𝒯 (laid A (w 0) φ δ N J) 𝒯' (w 0) φ δ N J := by
  obtain ⟨𝒯', hsub, hd'⟩ := h.exists_extend (J := J) hδ0 hδ hd hc
  exact ⟨𝒯',
    { sep := h.sep_laid hδ0 hδ
      sub := subset_laid _ _ _ _ _ _
      low := fun y hy hl => h.mem_laid_low hδ0 hy hl
      high := h.top
      ext := hsub
      del := hd'
      old := fun T hT hT' => Flat.old_of_centroid hd hd' hsub hT hT'
      clean := fun D hB => h.clean_laid hδ0 hδ hJ hcov hd' hB
      excess := fun D hD hB U hU => h.excess_le hδ0 hδ hJ hd hd' hsub hD hB hU
      exTop := fun U hU => h.excess_top hδ0 hδ hd' hU
      fit := fun U hU => h.fits_laid hδ0 hδ hU }⟩

/-- **Laying rows over the rim** (GAIN30, section 6, with repair G2 of referee sk293). -/
theorem rows_over_rim {A : Finset ℝ²} {n : ℕ} {𝒯 : Finset (Finset ℝ²)} {v : ℕ → ℝ²} {N J : ℕ} {β d δ : ℝ} (hopt : Erdos99Lean.IsMinimalOptimum n A)
    (hA : Erdos99Lean.IsBareHoop A) (hd : IsDelaunay A 𝒯) (hr : IsRun A v N) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hd0 : 0 < d) (hv : v N - v 0 = d • e β)
    (hb : ∀ j ≤ N, |cross (e β) (v j - v 0)| ≤ δ ^ 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) :
    ∃ 𝒯', RimRows A 𝒯 (laid A (v N) (β + π) δ N J) 𝒯' (v N) (β + π) δ N J := by
  obtain ⟨k, u, hH⟩ := isBareHoop_iff.1 hA
  have hF := flat_of_run hH.sep hH.interior_nonempty hr hN hd0 hv hb hδ0.le (by linarith)
  exact hF.rimRows hδ0 hδ hJ hd (fun T hT => ((hd.dtri hT).admissible_of_short_sides hH.sep (fun x hx => by
    obtain ⟨i, hi⟩ := hH.frontier_hull hx
    exact ⟨u i, hH.mem i, u (i + 1), hH.mem _, hi, (hH.side i).le⟩) fun x hx => hH.cover hopt hx).2) fun x hx => hH.cover hopt hx

/-- **The rectangle is there** as soon as the hull has a point `c` (the centre of the hoop) under the chord at depth at least `2DN`: it lies in the triangle of
`c` and the chord. For the runs of `ρ√D_n` sides of (F) and (H) 1 the depth of the centre is about `D_n/2`, and `2DN` is about `4ιρ²D_n`. -/
theorem box_of_run {A : Finset ℝ²} {v : ℕ → ℝ²} {N : ℕ} {β d δ D : ℝ} {c : ℝ²} (hs : Sep (A : Set ℝ²))
    (hi : (interior (convexHull ℝ (A : Set ℝ²))).Nonempty) (hr : IsRun A v N) (hN : 1 ≤ N) (hd : 0 < d) (hv : v N - v 0 = d • e β)
    (hb : ∀ j ≤ N, |cross (e β) (v j - v 0)| ≤ δ ^ 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hc : c ∈ hull A) (h0 : 0 ≤ pos (v N) (β + π) c)
    (h1 : pos (v N) (β + π) c ≤ N) (hD : 2 * D * N ≤ -lvl (v N) (β + π) c) : Flat.Box A (v N) (β + π) N D := by
  have hF := flat_of_run hs hi hr hN hd hv hb hδ0.le (by linarith)
  have hx := (abs_le.1 (hF.num hδ0 hδ le_rfl).1).1
  have e1 : v 0 - v N = d • e (β + π) := by rw [← neg_sub, hv, e_add_pi, smul_neg]
  have pa : pos (v N) (β + π) (v 0) = d := by
    rw [pos, e1, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e]
    ring
  have la : lvl (v N) (β + π) (v 0) = 0 := by
    rw [lvl, e1, real_inner_smul_left, inner_e_e, show β + π - (β + π + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  simp only [Nat.sub_self, Nat.sub_zero] at hx
  rw [pa] at hx
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have sub : ∀ p ∈ A, p ∈ hull A := fun p hp => subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  intro z z1 z2 z3 z4
  have hD0 : 1 / 2 ≤ D := by linarith
  set H := -lvl (v N) (β + π) c with hH
  have hH0 : 0 < H := by nlinarith
  set s := -lvl (v N) (β + π) z / H with hs'
  have se : s * H = -lvl (v N) (β + π) z := div_mul_cancel₀ _ hH0.ne'
  have s0 : 0 ≤ s := div_nonneg (by linarith) hH0.le
  have sN : s * N ≤ 1 / 2 := by
    refine le_of_mul_le_mul_right ?_ hH0
    have : -lvl (v N) (β + π) z * N ≤ D * N := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc s * N * H = (s * H) * N := by ring
      _ ≤ 1 / 2 * H := by rw [se]; linarith
  have s1 : s ≤ 1 / 2 := by nlinarith
  have sc : s * pos (v N) (β + π) c ≤ 1 / 2 := (mul_le_mul_of_nonneg_left h1 s0).trans sN
  have sc0 : 0 ≤ s * pos (v N) (β + π) c := mul_nonneg s0 h0
  have hds : 0 < (1 - s) * d := mul_pos (by linarith) hd
  -- the point of the chord on the line from `c` through `z`
  set t := (pos (v N) (β + π) z - s * pos (v N) (β + π) c) / ((1 - s) * d) with ht'
  have te : t * ((1 - s) * d) = pos (v N) (β + π) z - s * pos (v N) (β + π) c := div_mul_cancel₀ _ hds.ne'
  have t0 : 0 ≤ t := div_nonneg (by linarith) hds.le
  have hdN : d ≤ N := by
    have := (hF.px N le_rfl)
    simp only [Nat.sub_self, Nat.sub_zero] at this
    rw [pa] at this
    by_contra hc'
    have h3 : dist (v 0) (v N) ≤ N := by
      have : ∀ j ≤ N, dist (v 0) (v j) ≤ j := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have := dist_triangle (v 0) (v j) (v (j + 1))
          rw [(hr.2 j (by omega)).1] at this
          push_cast
          linarith [ih (by omega)]
      exact this N le_rfl
    rw [dist_eq_norm, e1, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hd.le] at h3
    exact hc' h3
  have sd : s * d ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hdN s0).trans sN
  have t1 : t ≤ 1 := (div_le_one hds).2 (by linarith)
  have hq : (1 - t) • v N + t • v 0 ∈ hull A :=
    (convex_convexHull ℝ _) (sub _ (hr.1 N le_rfl)) (sub _ (hr.1 0 (Nat.zero_le _))) (by linarith) t0 (by ring)
  have : z = (1 - s) • ((1 - t) • v N + t • v 0) + s • c := by
    refine eq_of_coords (z₀ := v N) (φ := β + π) ?_ ?_
    · rw [pos_comb _ _ _ _ (by ring), pos_comb _ _ _ _ (by ring), pos_self, pa]
      linarith
    · rw [lvl_comb _ _ _ _ (by ring), lvl_comb _ _ _ _ (by ring), lvl_self, la]
      linarith
  rw [this]
  exact (convex_convexHull ℝ _) hq hc (by linarith) s0 (by ring)

end

end E99Hoop.Rows
