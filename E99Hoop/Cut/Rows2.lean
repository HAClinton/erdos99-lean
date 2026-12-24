import E99Hoop.Cut.Rows

/-!
# Laying rows over the rim 2: the rows, separation, extension, covering, fit (Lean push HCUT, repair G2 of referee sk293)

Over a flat run (`Flat`, file `Rows`) lie the rows `1, …, J` of one exact unit lattice, `latO`: row `i` at the level `i·√3/2 + δ`, its points over
the positions between 0 and `N`; so row 1 has one point over each side of the run. `laid` is the union with `A`.
* `sep_laid` (i): the union is 1-separated, against all of `A`, also beyond the ends;
* `exists_extend` (ii): the triangulation of `A` is part of a Delaunay triangulation of the union;
* `cover_laid`: every point over the run between the rim and 0.8 above the top row is within 1 of the union;
* `fits_laid` (iv): in the rows the lattice fits exactly, with misfit 0;
* `mem_laid_low`: below level 1/2 the union is `A`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Rows

noncomputable section

/-- The height of a row, `√3/2`. -/
def ht : ℝ := √3 / 2

theorem ht_sq : ht ^ 2 = 3 / 4 := by
  rw [ht, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem ht_pos : 0 < ht := by unfold ht; positivity

theorem ht_gt : 0.866 < ht := by
  refine lt_of_pow_lt_pow_left₀ 2 ht_pos.le ?_
  rw [ht_sq]
  norm_num

theorem ht_lt : ht < 0.8661 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [ht_sq]
  norm_num

/-- The origin of the lattice of the rows: the first vertex, raised by `δ`. -/
def latO (z₀ : ℝ²) (φ δ : ℝ) : ℝ² := z₀ + δ • e (φ + π / 2)

/-- The site with the coordinates `a` along the rows and `i` across. -/
def rowPt (z₀ : ℝ²) (φ δ : ℝ) (a i : ℤ) : ℝ² := latO z₀ φ δ + ((a : ℝ) • e φ + (i : ℝ) • e (φ + π / 3))

section Coord

variable (z₀ : ℝ²) (φ δ : ℝ) (a i : ℤ)

theorem rowPt_mem : rowPt z₀ φ δ a i ∈ unitLattice φ (latO z₀ φ δ) := ⟨a, i, rfl⟩

theorem pos_rowPt : pos z₀ φ (rowPt z₀ φ δ a i) = a + i / 2 := by
  rw [rowPt, latO, add_assoc, pos_add, pos_self, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_e_e, inner_e_e, inner_e_e, add_sub_cancel_left, add_sub_cancel_left, sub_self, Real.cos_pi_div_two, Real.cos_zero,
    Real.cos_pi_div_three]
  ring

theorem lvl_rowPt : lvl z₀ φ (rowPt z₀ φ δ a i) = i * ht + δ := by
  rw [rowPt, latO, add_assoc, lvl_add, lvl_self, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_e_e, inner_e_e, inner_e_e, sub_self, show φ - (φ + π / 2) = -(π / 2) by ring, show φ + π / 3 - (φ + π / 2) = -(π / 6) by ring,
    Real.cos_neg, Real.cos_neg, Real.cos_pi_div_two, Real.cos_zero, Real.cos_pi_div_six, ht]
  ring

end Coord

open Classical in
/-- The rows `1, …, J` over the positions `0` to `N`. -/
def rows (z₀ : ℝ²) (φ δ : ℝ) (N J : ℕ) : Finset ℝ² :=
  ((Finset.Icc (-(J : ℤ)) (N : ℤ) ×ˢ Finset.Icc (1 : ℤ) (J : ℤ)).filter fun x : ℤ × ℤ => 0 ≤ 2 * x.1 + x.2 ∧ 2 * x.1 + x.2 ≤ 2 * (N : ℤ)).image fun x => rowPt z₀ φ δ x.1 x.2

theorem mem_rows {z₀ : ℝ²} {φ δ : ℝ} {N J : ℕ} {y : ℝ²} : y ∈ rows z₀ φ δ N J ↔
    ∃ a i : ℤ, 1 ≤ i ∧ i ≤ J ∧ 0 ≤ 2 * a + i ∧ 2 * a + i ≤ 2 * N ∧ y = rowPt z₀ φ δ a i := by
  classical
  simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, i, ⟨⟨-, h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨a, i, h1, h2, h3, h4, rfl⟩
  · rintro ⟨a, i, h1, h2, h3, h4, rfl⟩
    exact ⟨a, i, ⟨⟨⟨by omega, by omega⟩, h1, h2⟩, h3, h4⟩, rfl⟩

open Classical in
/-- The set `A` with the rows laid over it. -/
def laid (A : Finset ℝ²) (z₀ : ℝ²) (φ δ : ℝ) (N J : ℕ) : Finset ℝ² := A ∪ rows z₀ φ δ N J

theorem mem_laid {A : Finset ℝ²} {z₀ : ℝ²} {φ δ : ℝ} {N J : ℕ} {y : ℝ²} : y ∈ laid A z₀ φ δ N J ↔ y ∈ A ∨ y ∈ rows z₀ φ δ N J := by
  classical
  exact Finset.mem_union

theorem subset_laid (A : Finset ℝ²) (z₀ : ℝ²) (φ δ : ℝ) (N J : ℕ) : A ⊆ laid A z₀ φ δ N J := fun _ h => mem_laid.2 (Or.inl h)

theorem dist_lt_of_sq {a b : ℝ²} {r : ℝ} (hr : 0 ≤ r) (h : dist a b ^ 2 ≤ r ^ 2) : dist a b ≤ r :=
  le_of_sq_le_sq h hr

namespace Flat

variable {A : Finset ℝ²} {w : ℕ → ℝ²} {N J : ℕ} {φ δ : ℝ}

theorem lvl_hull (h : Flat A w N φ δ) {O : ℝ²} (hO : O ∈ hull A) : lvl (w 0) φ O ≤ δ ^ 2 := by
  have h1 : Convex ℝ {z | lvl (w 0) φ z ≤ δ ^ 2} := by
    intro x hx y hy s t hs ht hst
    have e1 : lvl (w 0) φ (s • x + t • y) = s * lvl (w 0) φ x + t * lvl (w 0) φ y := by
      obtain rfl : s = 1 - t := by linarith
      simp only [lvl, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    change lvl _ _ _ ≤ _
    rw [e1]
    have hx : lvl (w 0) φ x ≤ δ ^ 2 := hx
    have hy : lvl (w 0) φ y ≤ δ ^ 2 := hy
    nlinarith
  exact convexHull_min (fun p hp => h.top p hp) h1 hO

/-- **The first row is far from everything below:** of the two ends of the side below it, one is much nearer to a point under the rim. -/
theorem row_one_far (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {j : ℕ} (hj : j < N) {O : ℝ²} (hO : lvl (w 0) φ O ≤ δ ^ 2) :
    ∃ t, (t = w j ∨ t = w (j + 1)) ∧ dist O t ^ 2 + 0.4 ≤ dist O (rowPt (w 0) φ δ j 1) ^ 2 := by
  have h1 := abs_le.1 (h.px j hj.le)
  have h2 := abs_le.1 (h.px (j + 1) hj)
  have h3 := abs_le.1 (h.py j hj.le)
  have h4 := abs_le.1 (h.py (j + 1) hj)
  have hε : δ ^ 2 ≤ δ / 20 := by nlinarith
  have hh := ht_sq
  have hh1 := ht_gt
  push_cast at h1 h2
  have key : ∀ u a b Y : ℝ, 0 ≤ u → |a| ≤ δ ^ 2 → |b| ≤ δ ^ 2 → Y ≤ δ ^ 2 → (u - 1 / 2 - a) ^ 2 + (Y - b) ^ 2 + 0.4 ≤ u ^ 2 + (Y - (ht + δ)) ^ 2 := by
    intro u a b Y hu ha hb hY
    rw [abs_le] at ha hb
    have k1 : ht * ht ≤ (ht + δ - b) * (ht + δ + b - 2 * Y) := mul_le_mul (by linarith) (by linarith) ht_pos.le (by linarith)
    have k2 : (1 / 2 + a) ^ 2 ≤ 0.51 ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) (by linarith) 2
    have k3 : 0 ≤ u * (1 / 2 + a) := mul_nonneg hu (by linarith)
    nlinarith
  have er := dist_sq_pos_lvl (w 0) φ O (rowPt (w 0) φ δ j 1)
  rw [pos_rowPt, lvl_rowPt] at er
  push_cast at er
  rcases le_total ((j : ℝ) + 1 / 2) (pos (w 0) φ O) with hu | hu
  · refine ⟨_, Or.inr rfl, ?_⟩
    have := key (pos (w 0) φ O - (j + 1 / 2)) (pos (w 0) φ (w (j + 1)) - (j + 1)) (lvl (w 0) φ (w (j + 1))) (lvl (w 0) φ O) (by linarith)
      (abs_le.2 h2) (abs_le.2 h4) hO
    rw [er, dist_sq_pos_lvl (w 0) φ]
    convert this using 1 <;> ring
  · refine ⟨_, Or.inl rfl, ?_⟩
    have := key ((j + 1 / 2) - pos (w 0) φ O) (j - pos (w 0) φ (w j)) (lvl (w 0) φ (w j)) (lvl (w 0) φ O) (by linarith)
      (abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩) (abs_le.2 h3) hO
    rw [er, dist_sq_pos_lvl (w 0) φ]
    convert this using 1 <;> ring

/-- The first row keeps the distance 1 from the ends of the side below it. -/
theorem row_one_ends (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {j : ℕ} (hj : j < N) :
    1 ≤ dist (w j) (rowPt (w 0) φ δ j 1) ∧ 1 ≤ dist (w (j + 1)) (rowPt (w 0) φ δ j 1) := by
  have h1 := abs_le.1 (h.px j hj.le)
  have h2 := abs_le.1 (h.px (j + 1) hj)
  have h3 := abs_le.1 (h.py j hj.le)
  have h4 := abs_le.1 (h.py (j + 1) hj)
  have hε : δ ^ 2 ≤ δ / 20 := by nlinarith
  have hh := ht_sq
  have hh1 := ht_gt
  push_cast at h1 h2
  have key : ∀ u v : ℝ, 1 / 2 - δ ^ 2 ≤ u → ht + δ - δ ^ 2 ≤ v → 1 ≤ u ^ 2 + v ^ 2 := by
    intro u v hu hv
    have k1 : (1 / 2 - δ ^ 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
    have k2 : (ht + 0.95 * δ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have k3 : 0.866 * δ ≤ ht * δ := mul_le_mul_of_nonneg_right hh1.le hδ0.le
    nlinarith [sq_nonneg δ, sq_nonneg (δ ^ 2)]
  constructor <;> refine le_of_sq_le_sq ?_ dist_nonneg <;> rw [dist_sq_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, one_pow] <;> push_cast
  · have := key (j + 1 / 2 - pos (w 0) φ (w j)) (1 * ht + δ - lvl (w 0) φ (w j)) (by linarith [h1.2]) (by linarith [h3.2])
    linarith
  · have := key (pos (w 0) φ (w (j + 1)) - (j + 1 / 2)) (1 * ht + δ - lvl (w 0) φ (w (j + 1))) (by linarith [h2.1]) (by linarith [h4.2])
    linarith

/-- The higher rows are far from everything below. -/
theorem row_two_far (_h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {a i : ℤ} (hi : 2 ≤ i) {O : ℝ²} (hO : lvl (w 0) φ O ≤ δ ^ 2) :
    1 < dist O (rowPt (w 0) φ δ a i) := by
  have h1 := (abs_le.1 (abs_lvl_sub_le (w 0) φ O (rowPt (w 0) φ δ a i))).1
  rw [lvl_rowPt] at h1
  have h2 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h3 : 2 * ht ≤ i * ht := mul_le_mul_of_nonneg_right h2 ht_pos.le
  have hε : δ ^ 2 ≤ δ / 20 := by nlinarith
  linarith [ht_gt]

/-- The index of the side below a point of the first row. -/
theorem index_one {a : ℤ} (h0 : 0 ≤ 2 * a + 1) (h1 : 2 * a + 1 ≤ 2 * (N : ℤ)) : ∃ j : ℕ, j < N ∧ a = j :=
  ⟨a.toNat, by omega, by omega⟩

/-- **(i) The union is 1-separated.** -/
theorem sep_laid (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) : Sep (laid A (w 0) φ δ N J : Set ℝ²) := by
  have key : ∀ p ∈ A, ∀ q ∈ rows (w 0) φ δ N J, 1 ≤ dist p q := by
    intro p hp q hq
    obtain ⟨a, i, h1, -, h3, h4, rfl⟩ := mem_rows.1 hq
    rcases h1.eq_or_lt with rfl | hi
    · obtain ⟨j, hj, rfl⟩ := index_one h3 h4
      obtain ⟨t, ht, hd⟩ := h.row_one_far hδ0 hδ hj (h.top p hp)
      have ht' : t ∈ A := by
        rcases ht with rfl | rfl
        · exact h.mem _ hj.le
        · exact h.mem _ hj
      by_cases hpt : p = t
      · subst hpt
        rcases ht with rfl | rfl
        · exact (h.row_one_ends hδ0 hδ hj).1
        · exact (h.row_one_ends hδ0 hδ hj).2
      · have h5 : 1 ≤ dist p t := h.sep p hp t ht' hpt
        refine le_of_sq_le_sq ?_ dist_nonneg
        nlinarith
    · exact (h.row_two_far hδ0 hδ (by omega) (h.top p hp)).le
  intro p hp q hq hne
  rcases mem_laid.1 (Finset.mem_coe.1 hp) with hp | hp <;> rcases mem_laid.1 (Finset.mem_coe.1 hq) with hq | hq
  · exact h.sep p hp q hq hne
  · exact key p hp q hq
  · rw [dist_comm]
    exact key q hq p hp
  · obtain ⟨a, i, -, -, -, -, rfl⟩ := mem_rows.1 hp
    obtain ⟨a', i', -, -, -, -, rfl⟩ := mem_rows.1 hq
    exact sep_unitLattice φ _ _ (rowPt_mem _ _ _ _ _) _ (rowPt_mem _ _ _ _ _) hne

/-- **(ii) The triangles of `A` stay.** The circumcentres lie in the hull and the circumradii are at most 1, as at a hoop (C1, C3). -/
theorem exists_extend (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay A 𝒯)
    (hc : ∀ T ∈ 𝒯, ∃ (O : ℝ²) (r : ℝ), O ∈ hull A ∧ r ≤ 1 ∧ ∀ t ∈ T, dist t O = r) :
    ∃ 𝒯', 𝒯 ⊆ 𝒯' ∧ IsDelaunay (laid A (w 0) φ δ N J) 𝒯' := by
  refine hd.extend ⟨w 0, h.mem 0 (Nat.zero_le _)⟩ (subset_laid _ _ _ _ _ _) fun T hT c r hcr y hy => ?_
  obtain ⟨O, r', hO, hr', hOr⟩ := hc T hT
  obtain ⟨a, b, d, hT0⟩ := hd.exists_triOf hT
  obtain ⟨rfl, rfl⟩ := hT0.circum_unique hcr hOr
  have hOl := h.lvl_hull hO
  rcases mem_laid.1 hy with hy | hy
  · exact (hd.dtri hT).2 c r hcr y hy
  · obtain ⟨a, i, h1, -, h3, h4, rfl⟩ := mem_rows.1 hy
    rw [dist_comm]
    rcases h1.eq_or_lt with rfl | hi
    · obtain ⟨j, hj, rfl⟩ := index_one h3 h4
      obtain ⟨t, ht, hdt⟩ := h.row_one_far hδ0 hδ hj hOl
      have ht' : t ∈ A := by
        rcases ht with rfl | rfl
        · exact h.mem _ hj.le
        · exact h.mem _ hj
      have h5 := (hd.dtri hT).2 c r hcr t ht'
      rw [dist_comm] at h5
      refine h5.trans (le_of_sq_le_sq ?_ dist_nonneg)
      linarith
    · exact hr'.trans (h.row_two_far hδ0 hδ (by omega) hOl).le

/-- **The rows cover.** Every point over the run from 1/2 below the chord to 0.8 above the top row is within 1 of the union. -/
theorem cover_laid (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) {z : ℝ²} (h1 : 1 ≤ pos (w 0) φ z)
    (h2 : pos (w 0) φ z ≤ N - 1) (h3 : -(1 / 2) ≤ lvl (w 0) φ z) (h4 : lvl (w 0) φ z ≤ J * ht + δ + 0.8) :
    ∃ y ∈ laid A (w 0) φ δ N J, dist z y ≤ 1 := by
  have hh1 := ht_gt
  have hh2 := ht_lt
  have hε : δ ^ 2 ≤ 1 / 400 := by nlinarith
  rcases le_total (lvl (w 0) φ z) 0.8 with hl | hl
  · have k1 := abs_le.1 (abs_sub_round (pos (w 0) φ z))
    set n := round (pos (w 0) φ z)
    have n0 : (0 : ℤ) ≤ n := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have : (0 : ℤ) < n + 1 := by exact_mod_cast this
      omega
    have n1 : n ≤ N := by
      have : (n : ℝ) ≤ N := by linarith
      exact_mod_cast this
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le n0
    rw [hj] at k1 n1
    have hjN : j ≤ N := by exact_mod_cast n1
    refine ⟨w j, mem_laid.2 (Or.inl (h.mem j hjN)), dist_lt_of_sq zero_le_one ?_⟩
    have g1 := abs_le.1 (h.px j hjN)
    have g2 := abs_le.1 (h.py j hjN)
    rw [Int.cast_natCast] at k1
    rw [dist_sq_pos_lvl (w 0) φ]
    have f1 : (pos (w 0) φ z - pos (w 0) φ (w j)) ^ 2 ≤ 0.51 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have f2 : (lvl (w 0) φ z - lvl (w 0) φ (w j)) ^ 2 ≤ 0.81 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · -- a row at a distance of at most 0.8
    obtain ⟨i, hi1, hiJ, hi⟩ : ∃ i : ℤ, 1 ≤ i ∧ i ≤ J ∧ |lvl (w 0) φ z - (i * ht + δ)| ≤ 0.8 := by
      set t := (lvl (w 0) φ z - δ) / ht with ht'
      have e1 : lvl (w 0) φ z = t * ht + δ := by rw [ht', div_mul_cancel₀ _ ht_pos.ne']; ring
      rcases le_total (J : ℝ) t with hJt | hJt
      · refine ⟨J, by exact_mod_cast hJ, le_rfl, abs_le.2 ⟨?_, ?_⟩⟩
        · have := mul_le_mul_of_nonneg_right hJt ht_pos.le
          push_cast
          linarith
        · push_cast
          linarith
      · rcases le_total t 1 with ht1 | ht1
        · refine ⟨1, le_rfl, by exact_mod_cast hJ, abs_le.2 ⟨?_, ?_⟩⟩
          · push_cast
            linarith
          · have := mul_le_mul_of_nonneg_right ht1 ht_pos.le
            push_cast
            linarith
        · have k1 := abs_le.1 (abs_sub_round t)
          refine ⟨round t, ?_, ?_, ?_⟩
          · have : (0 : ℝ) < round t := by linarith
            have : (0 : ℤ) < round t := by exact_mod_cast this
            omega
          · have h5 : (round t : ℝ) < (J : ℝ) + 1 := by linarith
            have h5 : round t < (J : ℤ) + 1 := by exact_mod_cast h5
            omega
          · rw [e1, show t * ht + δ - ((round t : ℝ) * ht + δ) = (t - round t) * ht by ring, abs_mul, abs_of_pos ht_pos]
            have := mul_le_mul_of_nonneg_right (abs_sub_round t) ht_pos.le
            linarith
    have k1 := abs_le.1 (abs_sub_round (pos (w 0) φ z - i / 2))
    set a := round (pos (w 0) φ z - i / 2)
    have a0 : 0 ≤ 2 * a + i := by
      have : (0 : ℝ) ≤ 2 * a + i := by linarith
      exact_mod_cast this
    have a1 : 2 * a + i ≤ 2 * N := by
      have : (2 : ℝ) * a + i ≤ 2 * N := by linarith
      exact_mod_cast this
    refine ⟨_, mem_laid.2 (Or.inr (mem_rows.2 ⟨a, i, hi1, hiJ, a0, a1, rfl⟩)), dist_lt_of_sq zero_le_one ?_⟩
    rw [dist_sq_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt]
    have f1 : (pos (w 0) φ z - (a + i / 2)) ^ 2 ≤ 0.5 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have f2 : (lvl (w 0) φ z - (i * ht + δ)) ^ 2 ≤ 0.8 ^ 2 := sq_le_sq' (abs_le.1 hi).1 (abs_le.1 hi).2
    linarith

/-- Below level 1/2 there is nothing new. -/
theorem mem_laid_low (_h : Flat A w N φ δ) (hδ0 : 0 < δ) {y : ℝ²} (hy : y ∈ laid A (w 0) φ δ N J) (hl : lvl (w 0) φ y ≤ 1 / 2) : y ∈ A := by
  rcases mem_laid.1 hy with hy | hy
  · exact hy
  · obtain ⟨a, i, h1, -, -, -, rfl⟩ := mem_rows.1 hy
    rw [lvl_rowPt] at hl
    have h2 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h3 : 1 * ht ≤ i * ht := mul_le_mul_of_nonneg_right h2 ht_pos.le
    linarith [ht_gt]

/-- **(iv) In the rows the lattice fits exactly.** -/
theorem fits_laid (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {U : Set ℝ²}
    (hU : ∀ z ∈ U, 0 ≤ pos (w 0) φ z ∧ pos (w 0) φ z ≤ N ∧ 1 / 2 ≤ lvl (w 0) φ z ∧ lvl (w 0) φ z ≤ J * ht + δ) :
    Fits (unitLattice φ (latO (w 0) φ δ)) (laid A (w 0) φ δ N J) U 0 0 := by
  refine ⟨∅, ∅, by simp, by simp, fun y hy _ => ⟨y, ?_, by simp⟩, fun x hx _ => ⟨x, ?_, by simp⟩⟩
  · rcases mem_laid.1 (Finset.mem_coe.1 hy.1) with hA | hR
    · have h1 := h.top y hA
      have h2 := (hU y hy.2).2.2.1
      nlinarith
    · obtain ⟨a, i, -, -, -, -, rfl⟩ := mem_rows.1 hR
      exact rowPt_mem _ _ _ _ _
  · obtain ⟨⟨a, i, rfl⟩, hxU⟩ := hx
    change rowPt (w 0) φ δ a i ∈ U at hxU
    obtain ⟨h1, h2, h3, h4⟩ := hU _ hxU
    rw [pos_rowPt] at h1 h2
    rw [lvl_rowPt] at h3 h4
    refine Finset.mem_coe.2 (mem_laid.2 (Or.inr (mem_rows.2 ⟨a, i, ?_, ?_, ?_, ?_, rfl⟩)))
    · have : (0 : ℝ) < i := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) ht_pos.le
        linarith
      have : (0 : ℤ) < i := by exact_mod_cast this
      omega
    · have : (i : ℝ) ≤ J := le_of_mul_le_mul_right (by linarith) ht_pos
      exact_mod_cast this
    · have : (0 : ℝ) ≤ 2 * a + i := by linarith
      exact_mod_cast this
    · have : (2 : ℝ) * a + i ≤ 2 * N := by linarith
      exact_mod_cast this

end Flat

end

end E99Hoop.Rows
