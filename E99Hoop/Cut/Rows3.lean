import E99Hoop.Cut.Rows2

/-!
# Laying rows over the rim 3: the new triangles (Lean push HCUT, repair G2 of referee sk293)

`mem_of_strict`: a triangle whose circumdisk holds no other point of `Y`, not even on its circle, belongs to every Delaunay triangulation of `Y`. The
condition is the power of a point, a polynomial in the coordinates; no circumcentre is needed.
With it, every Delaunay triangulation of the union `laid` holds
* `upTri_mem`: the triangle over each side of the run, up to the point of row 1 over it, of excess at most `δ`;
* `downTri_mem`: the triangle under each step of row 1, down to the vertex below it, of excess at most `δ`;
* `latUp_mem`, `latDown_mem`: the unit triangles of the lattice between two rows, of excess 0.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop.Rows

noncomputable section

/- ### Triangles by three corners -/

open Classical in
/-- The vertex set `{a, b, c}`. -/
def tri3 (a b c : ℝ²) : Finset ℝ² := {a, b, c}

theorem tri3_triOf {a b c : ℝ²} (h : 0 < ori a b c) : TriOf (tri3 a b c) a b c := ⟨by simp [tri3], h⟩

theorem mem_tri3 {a b c t : ℝ²} : t ∈ tri3 a b c ↔ t = a ∨ t = b ∨ t = c := by simp [tri3]

theorem exF_tri3 {a b c : ℝ²} (h : 0 < ori a b c) : exF (tri3 a b c) = (ori a b c - ht) / 2 := by
  rw [exF, (tri3_triOf h).triVol_eq_ori, ht]
  ring

theorem inner_pos_lvl (z₀ : ℝ²) (φ : ℝ) (a b d : ℝ²) : (inner ℝ (a - d) (b - d) : ℝ) =
    (pos z₀ φ a - pos z₀ φ d) * (pos z₀ φ b - pos z₀ φ d) + (lvl z₀ φ a - lvl z₀ φ d) * (lvl z₀ φ b - lvl z₀ φ d) := by
  rw [pos_sub, pos_sub, lvl_sub, lvl_sub]
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.sub_apply]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination -((a 0 - d 0) * (b 0 - d 0) + (a 1 - d 1) * (b 1 - d 1)) * h

theorem inner_dist (a b d : ℝ²) : (inner ℝ (a - d) (b - d) : ℝ) = (dist a d ^ 2 + dist b d ^ 2 - dist a b ^ 2) / 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, inner_eq]
  simp only [PiLp.sub_apply]
  ring

/-- **A strictly Delaunay triangle belongs to every Delaunay triangulation.** -/
theorem mem_of_strict {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay Y 𝒯) {a b c : ℝ²} (h : 0 < ori a b c) (ha : a ∈ Y) (hb : b ∈ Y)
    (hc : c ∈ Y) (hs : ∀ y ∈ Y, y ≠ a → y ≠ b → y ≠ c →
      0 < ori a b c * inner ℝ (a - y) (b - y) + ori b a y * inner ℝ (a - c) (b - c)) : tri3 a b c ∈ 𝒯 := by
  have hT := tri3_triOf h
  obtain ⟨O, r, hr, hO⟩ := hT.circum
  have hfar : ∀ y ∈ Y, y ∉ tri3 a b c → r < dist y O := by
    intro y hy hyT
    rw [mem_tri3, not_or, not_or] at hyT
    have h1 := hs y hy hyT.1 hyT.2.1 hyT.2.2
    rw [← power_eq (hO a hT.ha) (hO b hT.hb) (hO c hT.hc)] at h1
    have h2 := (mul_pos_iff_of_pos_right h).1 h1
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by linarith)
  have hsub : tri3 a b c ⊆ Y := by
    intro t ht
    rcases mem_tri3.1 ht with rfl | rfl | rfl <;> assumption
  obtain ⟨z, hz⟩ := hT.int_nonempty
  obtain ⟨S, hS, hzS⟩ := hd.exists_mem (convexHull_mono (Finset.coe_subset.2 hsub) (interior_subset hz))
  obtain ⟨a', b', c', hS0⟩ := hd.exists_triOf hS
  obtain ⟨O', r', hr', hO'⟩ := hS0.circum
  have hne := interior_inter_of_mem (convex_convexHull ℝ _) hS0.int_nonempty hz hzS
  have hall : ∀ y ∈ Y, r ≤ dist y O := by
    intro y hy
    by_cases hyT : y ∈ tri3 a b c
    · exact (hO y hyT).ge
    · exact (hfar y hy hyT).le
  obtain ⟨rfl, rfl⟩ := same_circle_of_inter hT hS0 hr.le hr'.le hO hO' (fun t ht => hd.empty S hS O' r' hO' t (hsub ht))
    (fun t ht => hall t ((hd.triple S hS).1 ht)) hne
  have hST : S ⊆ tri3 a b c := by
    intro t ht
    by_contra hc
    exact absurd (hO' t ht) (hfar t ((hd.triple S hS).1 ht) hc).ne'
  have : S = tri3 a b c := Finset.eq_of_subset_of_card_le hST (by rw [hT.card, (hd.triple S hS).2.1])
  rwa [← this]

/- ### The inequalities in numbers -/

theorem up_bd {K M p q : ℝ} (p1 : -0.005 ≤ p) (p2 : p ≤ 0.005) (q1 : -0.005 ≤ q) (q2 : q ≤ 0.005) (K1 : -0.93 ≤ K) (K2 : K ≤ 0.93)
    (M1 : -0.61 ≤ M) (M2 : M ≤ 0.61) : |p * M - K * q| ≤ 0.01 := by
  have d1 : |p * M| ≤ 0.005 * 0.61 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨p1, p2⟩) (abs_le.2 ⟨M1, M2⟩) (abs_nonneg _) (by norm_num)
  have d2 : |K * q| ≤ 0.93 * 0.005 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨K1, K2⟩) (abs_le.2 ⟨q1, q2⟩) (abs_nonneg _) (by norm_num)
  rw [abs_le] at d1 d2 ⊢
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2]

theorem up_fin {K B G u s : ℝ} (K1 : 0.85 ≤ K) (hB : |B| ≤ 0.01) (h : (s = 0 ∧ 1 ≤ |u|) ∨ (0.866 ≤ s ∧ 1 ≤ G)) :
    0 < K * u ^ 2 + u * B + s * G := by
  have c2 : -(|u| * 0.01) ≤ u * B := by
    have := mul_le_mul_of_nonneg_left hB (abs_nonneg u)
    rw [← abs_mul] at this
    linarith [neg_abs_le (u * B)]
  have c3 : 0.85 * |u| ^ 2 ≤ K * u ^ 2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right K1 (sq_nonneg u)
  have c4 := abs_nonneg u
  generalize |u| = t at *
  rcases h with ⟨rfl, hu⟩ | ⟨hs, hG⟩
  · rw [zero_mul]
    nlinarith
  · have g3 : 0.866 * 1 ≤ s * G := mul_le_mul hs hG (by norm_num) (by linarith)
    have g4 : 0.02 * t ≤ 0.85 * t ^ 2 + 0.02 := by nlinarith [sq_nonneg (t - 0.02)]
    linarith

theorem up_num_aux {u s e₁ e₂ y₁ y₂ H K M : ℝ} (he₁ : |e₁| ≤ 1 / 400) (he₂ : |e₂| ≤ 1 / 400) (hy₁ : |y₁| ≤ 1 / 400) (hy₂ : |y₂| ≤ 1 / 400)
    (hH : 0.866 ≤ H) (hH1 : H ≤ 0.917) (h : (s = 0 ∧ 1 ≤ |u|) ∨ 0.866 ≤ s)
    (hK : K = (1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H - y₁) - (y₂ - y₁) * (0 - (-(1 / 2) + e₁)))
    (hM : M = (-(1 / 2) + e₁ - 0) * (1 / 2 + e₂ - 0) + (y₁ - H) * (y₂ - H)) :
    0 < K * ((-(1 / 2) + e₁ - u) * (1 / 2 + e₂ - u) + (y₁ - (H + s)) * (y₂ - (H + s))) -
      ((1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H + s - y₁) - (y₂ - y₁) * (u - (-(1 / 2) + e₁))) * M := by
  rw [abs_le] at he₁ he₂ hy₁ hy₂
  have a1 : 0.995 * 0.8635 ≤ (1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H - y₁) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have a2 : (1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H - y₁) ≤ 1.005 * 0.92 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have a3 : |(y₂ - y₁) * (0 - (-(1 / 2) + e₁))| ≤ 0.005 * 0.51 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  rw [abs_le] at a3
  have K1 : 0.85 ≤ K := by linarith
  have K2 : K ≤ 0.93 := by linarith
  have b1 : 0.8635 * 0.8635 ≤ (H - y₁) * (H - y₂) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have b2 : (H - y₁) * (H - y₂) ≤ 0.92 * 0.92 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have b3 : 0.4975 * 0.4975 ≤ (1 / 2 - e₁) * (1 / 2 + e₂) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have b4 : (1 / 2 - e₁) * (1 / 2 + e₂) ≤ 0.5025 * 0.5025 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have hM' : M = (H - y₁) * (H - y₂) - (1 / 2 - e₁) * (1 / 2 + e₂) := by rw [hM]; ring
  have M1 : 0.4 ≤ M := by linarith
  have M2 : M ≤ 0.61 := by linarith
  have key : K * ((-(1 / 2) + e₁ - u) * (1 / 2 + e₂ - u) + (y₁ - (H + s)) * (y₂ - (H + s))) -
      ((1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H + s - y₁) - (y₂ - y₁) * (u - (-(1 / 2) + e₁))) * M =
      K * u ^ 2 + u * ((y₂ - y₁) * M - K * (e₁ + e₂)) + s * (K * (2 * H + s - y₁ - y₂) - (1 + e₂ - e₁) * M) := by
    have h1 : (1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H + s - y₁) - (y₂ - y₁) * (u - (-(1 / 2) + e₁)) = K + (1 + e₂ - e₁) * s - (y₂ - y₁) * u := by
      rw [hK]; ring
    have h2 : (-(1 / 2) + e₁ - u) * (1 / 2 + e₂ - u) + (y₁ - (H + s)) * (y₂ - (H + s)) = M + u ^ 2 - u * (e₁ + e₂) + s * (2 * H + s - y₁ - y₂) := by
      rw [hM]; ring
    rw [h1, h2]
    ring
  rw [key]
  clear key hK hM hM' a1 a2 a3 b1 b2 b3 b4
  refine up_fin K1 (up_bd (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) K2 (by linarith) M2) ?_
  rcases h with ⟨rfl, hu⟩ | hs
  · exact Or.inl ⟨rfl, hu⟩
  · refine Or.inr ⟨hs, ?_⟩
    have g1 : 0.85 * 2.5 ≤ K * (2 * H + s - y₁ - y₂) := mul_le_mul K1 (by linarith) (by norm_num) (by linarith)
    have g2 : (1 + e₂ - e₁) * M ≤ 1.005 * 0.61 := mul_le_mul (by linarith) M2 (by linarith) (by norm_num)
    linarith

/-- A site of the rows against the triangle over a side. -/
theorem up_num {u s e₁ e₂ y₁ y₂ H : ℝ} (he₁ : |e₁| ≤ 1 / 400) (he₂ : |e₂| ≤ 1 / 400) (hy₁ : |y₁| ≤ 1 / 400) (hy₂ : |y₂| ≤ 1 / 400)
    (hH : 0.866 ≤ H) (hH1 : H ≤ 0.917) (h : (s = 0 ∧ 1 ≤ |u|) ∨ 0.866 ≤ s) :
    0 < ((1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H - y₁) - (y₂ - y₁) * (0 - (-(1 / 2) + e₁))) *
        ((-(1 / 2) + e₁ - u) * (1 / 2 + e₂ - u) + (y₁ - (H + s)) * (y₂ - (H + s))) -
      ((1 / 2 + e₂ - (-(1 / 2) + e₁)) * (H + s - y₁) - (y₂ - y₁) * (u - (-(1 / 2) + e₁))) *
        ((-(1 / 2) + e₁ - 0) * (1 / 2 + e₂ - 0) + (y₁ - H) * (y₂ - H)) :=
  up_num_aux he₁ he₂ hy₁ hy₂ hH hH1 h rfl rfl

/-- A site of the rows against the triangle under a step of row 1; `s` is the depth under row 1. -/
theorem down_num_row {u s ex y H : ℝ} (hy : |y| ≤ 1 / 400) (hH : 0.866 ≤ H)
    (h : (s = 0 ∧ 1 ≤ |u|) ∨ s ≤ -0.866) :
    0 < (H - y) * (u ^ 2 - 1 / 4 + s ^ 2) - s * (ex ^ 2 - 1 / 4 + (H - y) ^ 2) := by
  rw [abs_le] at hy
  have hK : 0.86 ≤ H - y := by linarith
  have hM : 0 ≤ ex ^ 2 - 1 / 4 + (H - y) ^ 2 := by nlinarith [sq_nonneg ex]
  rcases h with ⟨rfl, hu⟩ | hs
  · have : 1 ≤ u ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hu
    rw [zero_mul, sub_zero]
    exact mul_pos (by linarith) (by linarith)
  · have h1 : 0.4 ≤ s ^ 2 - 1 / 4 := by nlinarith
    have h2 : 0 < (H - y) * (u ^ 2 - 1 / 4 + s ^ 2) := mul_pos (by linarith) (by linarith [sq_nonneg u])
    have h3 : 0 ≤ -s * (ex ^ 2 - 1 / 4 + (H - y) ^ 2) := mul_nonneg (by linarith) hM
    linarith

/-- A point below the rim against that triangle. -/
theorem down_num_low {u v ex y H : ℝ} (he : |ex| ≤ 1 / 400) (hy : |y| ≤ 1 / 400) (hH : 0.866 ≤ H) (hH1 : H ≤ 0.917) (hv : v ≤ 1 / 400)
    (hd : 1 ≤ (u - ex) ^ 2 + (v - y) ^ 2) :
    0 < (H - y) * (u ^ 2 - 1 / 4 + (H - v) ^ 2) - (H - v) * (ex ^ 2 - 1 / 4 + (H - y) ^ 2) := by
  rw [abs_le] at he hy
  have key : (H - y) * (u ^ 2 - 1 / 4 + (H - v) ^ 2) - (H - v) * (ex ^ 2 - 1 / 4 + (H - y) ^ 2) =
      (H - y) * u ^ 2 + ((H - y) * (H - v) + 1 / 4) * (y - v) - (H - v) * ex ^ 2 := by ring
  rw [key]
  have hK : 0.86 ≤ H - y := by linarith
  have hK1 : H - y ≤ 0.92 := by linarith
  have hs : 0.86 ≤ H - v := by linarith
  have hex : ex ^ 2 ≤ 0.01 := by nlinarith
  have h1 : (H - v) * ex ^ 2 ≤ (H - v) * 0.01 := mul_le_mul_of_nonneg_left hex (by linarith)
  have h2 : 0.86 * (H - v) ≤ (H - y) * (H - v) := mul_le_mul_of_nonneg_right hK (by linarith)
  rcases le_total (1 / 2) (y - v) with ht | ht
  · have h3 : ((H - y) * (H - v) + 1 / 4) * (1 / 2) ≤ ((H - y) * (H - v) + 1 / 4) * (y - v) := mul_le_mul_of_nonneg_left ht (by linarith)
    have h4 : 0 ≤ (H - y) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have h3 : (v - y) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h4 : 0.7 ≤ u ^ 2 := by
      by_contra hc
      have k1 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := u) (b := 0.84) (by linarith) (by norm_num))
      have k2 : (u - ex) ^ 2 ≤ 0.85 ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
    have h5 : 0.86 * 0.7 ≤ (H - y) * u ^ 2 := mul_le_mul hK h4 (by norm_num) (by linarith)
    have h6 : (H - y) * (H - v) ≤ 0.92 * 1.43 := mul_le_mul hK1 (by linarith) (by linarith) (by norm_num)
    have h7 : ((H - y) * (H - v) + 1 / 4) * (-(1 / 200)) ≤ ((H - y) * (H - v) + 1 / 4) * (y - v) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- Two sites: `m, k` are the coordinates seen from one corner of a unit triangle. -/
theorem lat_int {m k : ℤ} (h1 : ¬(m = 0 ∧ k = 0)) (h2 : ¬(m = 1 ∧ k = 0)) (h3 : ¬(m = 0 ∧ k = 1)) : 0 < m ^ 2 + m * k + k ^ 2 - m - k := by
  by_contra hc
  have h4 : m ^ 2 + k ^ 2 + (m + k - 1) ^ 2 ≤ 1 := by nlinarith
  have m1 : m ≤ 1 := by nlinarith [sq_nonneg k, sq_nonneg (m + k - 1)]
  have m2 : -1 ≤ m := by nlinarith [sq_nonneg k, sq_nonneg (m + k - 1)]
  have k1 : k ≤ 1 := by nlinarith [sq_nonneg m, sq_nonneg (m + k - 1)]
  have k2 : -1 ≤ k := by nlinarith [sq_nonneg m, sq_nonneg (m + k - 1)]
  interval_cases m <;> interval_cases k <;> simp_all

/-- A site against a unit triangle of the lattice. -/
theorem lat_num_row {m k : ℤ} {u : ℝ} (hu : 2 * u = 2 * m + k - 1) (h1 : ¬(m = 0 ∧ k = 0)) (h2 : ¬(m = 1 ∧ k = 0)) (h3 : ¬(m = 0 ∧ k = 1)) :
    0 < ht * (u ^ 2 - 1 / 4 + (k * ht) ^ 2) - k * ht * (1 / 2) := by
  have h4 : (0 : ℝ) < (m : ℝ) ^ 2 + m * k + (k : ℝ) ^ 2 - m - k := by exact_mod_cast lat_int h1 h2 h3
  have h5 : ht * (u ^ 2 - 1 / 4 + (k * ht) ^ 2) - k * ht * (1 / 2) = ht * ((m : ℝ) ^ 2 + m * k + (k : ℝ) ^ 2 - m - k) := by
    obtain rfl : u = (2 * m + k - 1) / 2 := by linarith
    rw [mul_pow, ht_sq]
    ring
  rw [h5]
  exact mul_pos ht_pos h4

/-- A point far off the edge against a unit triangle. -/
theorem lat_num_low {u s : ℝ} (hs : s ≤ -0.8 ∨ 0.9 ≤ s) : 0 < ht * (u ^ 2 - 1 / 4 + s ^ 2) - s * (1 / 2) := by
  have h1 := ht_gt
  have h2 : 0.35 ≤ s ^ 2 - 1 / 4 := by rcases hs with hs | hs <;> nlinarith
  have h3 : 0.866 * (s ^ 2 - 1 / 4) ≤ ht * (u ^ 2 - 1 / 4 + s ^ 2) := mul_le_mul h1.le (by linarith [sq_nonneg u]) (by linarith) ht_pos.le
  rcases hs with hs | hs <;> nlinarith

namespace Flat

variable {A : Finset ℝ²} {w : ℕ → ℝ²} {N J : ℕ} {φ δ : ℝ} {𝒯 : Finset (Finset ℝ²)}

/-- The vertices in numbers. -/
theorem num (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {j : ℕ} (hj : j ≤ N) :
    |pos (w 0) φ (w j) - j| ≤ 1 / 400 ∧ |lvl (w 0) φ (w j)| ≤ 1 / 400 := by
  have : δ ^ 2 ≤ 1 / 400 := by nlinarith
  exact ⟨(h.px j hj).trans this, (h.py j hj).trans this⟩

theorem rowPt_mem_laid (_h : Flat A w N φ δ) {a i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ J) (h3 : 0 ≤ 2 * a + i) (h4 : 2 * a + i ≤ 2 * N) :
    rowPt (w 0) φ δ a i ∈ laid A (w 0) φ δ N J := mem_laid.2 (Or.inr (mem_rows.2 ⟨a, i, h1, h2, h3, h4, rfl⟩))

theorem ori_up (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) {j : ℕ} (hj : j < N) :
    0 < ori (w j) (w (j + 1)) (rowPt (w 0) φ δ j 1) ∧ ori (w j) (w (j + 1)) (rowPt (w 0) φ δ j 1) ≤ ht + 2 * δ := by
  obtain ⟨x1, y1⟩ := h.num hδ0 hδ hj.le
  obtain ⟨x2, y2⟩ := h.num hδ0 hδ (show j + 1 ≤ N from hj)
  have y1' := abs_le.1 (h.py j hj.le)
  have y2' := abs_le.1 (h.py (j + 1) hj)
  have hs := dist_sq_pos_lvl (w 0) φ (w (j + 1)) (w j)
  rw [dist_comm, h.side j hj, one_pow] at hs
  have hh1 := ht_gt
  have hh2 := ht_lt
  have hε : δ ^ 2 ≤ δ / 20 := by nlinarith
  rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt]
  rw [abs_le] at x1 x2 y1 y2
  push_cast at x1 x2 ⊢
  generalize pos (w 0) φ (w j) = p at *
  generalize pos (w 0) φ (w (j + 1)) = q at *
  generalize lvl (w 0) φ (w j) = r at *
  generalize lvl (w 0) φ (w (j + 1)) = s at *
  have g1 : |(s - r) * (j + 1 / 2 - p)| ≤ 2 * δ ^ 2 * 0.51 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  rw [abs_le] at g1
  have g2 : 0.99 * 0.86 ≤ (q - p) * (1 * ht + δ - r) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have g3 : q - p ≤ 1 := by nlinarith [sq_nonneg (s - r)]
  have g4 : (q - p) * (1 * ht + δ - r) ≤ 1 * (ht + δ + δ ^ 2) := mul_le_mul g3 (by linarith) (by linarith) zero_le_one
  constructor <;> nlinarith

/-- **The triangle over a side.** -/
theorem upTri_mem (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯) {j : ℕ} (hj : j < N) :
    tri3 (w j) (w (j + 1)) (rowPt (w 0) φ δ j 1) ∈ 𝒯 ∧ exF (tri3 (w j) (w (j + 1)) (rowPt (w 0) φ δ j 1)) ≤ δ := by
  obtain ⟨hK, hK2⟩ := h.ori_up hδ0 hδ hj
  refine ⟨?_, by rw [exF_tri3 hK]; linarith⟩
  have ha := h.mem j hj.le
  have hb := h.mem (j + 1) hj
  refine mem_of_strict hd hK (mem_laid.2 (Or.inl ha)) (mem_laid.2 (Or.inl hb))
    (h.rowPt_mem_laid le_rfl (by exact_mod_cast hJ) (by omega) (by omega)) fun y hy hya hyb hyc => ?_
  obtain ⟨e1, e2⟩ := h.row_one_ends hδ0 hδ hj
  rcases mem_laid.1 hy with hy | hy
  · -- a point of `A` lies below the line of the side and at distance at least 1 from its ends
    have d1 := h.sep _ ha y hy hya.symm
    have d2 := h.sep _ hb y hy hyb.symm
    have i1 : 0 < (inner ℝ (w j - y) (w (j + 1) - y) : ℝ) := by
      rw [inner_dist, h.side j hj]
      nlinarith
    have i2 : 0 ≤ (inner ℝ (w j - rowPt (w 0) φ δ j 1) (w (j + 1) - rowPt (w 0) φ δ j 1) : ℝ) := by
      rw [inner_dist, h.side j hj]
      nlinarith
    have i3 : 0 ≤ ori (w (j + 1)) (w j) y := by
      rw [ori_swap, neg_nonneg]
      exact h.right j hj y hy
    exact add_pos_of_pos_of_nonneg (mul_pos hK i1) (mul_nonneg i3 i2)
  · obtain ⟨a, i, h1, -, -, -, rfl⟩ := mem_rows.1 hy
    obtain ⟨x1, y1⟩ := h.num hδ0 hδ hj.le
    obtain ⟨x2, y2⟩ := h.num hδ0 hδ (show j + 1 ≤ N from hj)
    have hh1 := ht_gt
    have hh2 := ht_lt
    have hcase : ((((i : ℝ) - 1) * ht = 0 ∧ 1 ≤ |(a : ℝ) + i / 2 - (j + 1 / 2)|) ∨ 0.866 ≤ ((i : ℝ) - 1) * ht) := by
      rcases h1.eq_or_lt with rfl | hi
      · left
        have hne : a - j ≠ 0 := fun h0 => hyc (by rw [show a = (j : ℤ) by omega])
        have := Int.one_le_abs hne
        have : (1 : ℝ) ≤ |(a : ℝ) - j| := by exact_mod_cast this
        refine ⟨by simp, ?_⟩
        convert this using 2
        push_cast
        ring
      · right
        have : (2 : ℝ) ≤ i := by exact_mod_cast (show (2 : ℤ) ≤ i by omega)
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (i : ℝ) - 1 by linarith) ht_pos.le
        linarith
    have := up_num (u := (a : ℝ) + i / 2 - (j + 1 / 2)) (s := ((i : ℝ) - 1) * ht) (e₁ := pos (w 0) φ (w j) - j)
      (e₂ := pos (w 0) φ (w (j + 1)) - (j + 1 : ℕ)) (H := ht + δ) x1 x2 y1 y2 (by linarith) (by linarith) hcase
    rw [ori_pos_lvl (w 0) φ, ori_pos_lvl (w 0) φ, inner_pos_lvl (w 0) φ, inner_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast at this ⊢
    refine lt_of_lt_of_eq this ?_
    ring

/-- **The triangle under a step of row 1.** -/
theorem downTri_mem (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hJ : 1 ≤ J) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯) {j : ℕ}
    (hj : j + 1 < N) : 0 < ori (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1)) ∧
      tri3 (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1)) ∈ 𝒯 ∧
      exF (tri3 (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1))) ≤ δ := by
  obtain ⟨x2, y2⟩ := h.num hδ0 hδ hj.le
  have y2' := abs_le.1 (h.py (j + 1) hj.le)
  have hh1 := ht_gt
  have hh2 := ht_lt
  have hε : δ ^ 2 ≤ δ / 20 := by nlinarith
  have hK : ori (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1)) = ht + δ - lvl (w 0) φ (w (j + 1)) := by
    rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast
    ring
  have hK0 : 0 < ori (rowPt (w 0) φ δ (j + 1 : ℕ) 1) (rowPt (w 0) φ δ j 1) (w (j + 1)) := by
    rw [hK]
    linarith
  refine ⟨hK0, ?_, by rw [exF_tri3 hK0, hK]; linarith⟩
  have hb := h.mem (j + 1) hj.le
  refine mem_of_strict hd hK0 (h.rowPt_mem_laid le_rfl (by exact_mod_cast hJ) (by omega) (by omega))
    (h.rowPt_mem_laid le_rfl (by exact_mod_cast hJ) (by omega) (by omega)) (mem_laid.2 (Or.inl hb)) fun y hy hya hyb hyc => ?_
  rcases mem_laid.1 hy with hy | hy
  · have d1 := h.sep y hy _ hb hyc
    have d2 : 1 ≤ dist y (w (j + 1)) ^ 2 := one_le_pow₀ d1
    rw [dist_sq_pos_lvl (w 0) φ] at d2
    have hv : lvl (w 0) φ y ≤ 1 / 400 := (h.top y hy).trans (by nlinarith)
    have := down_num_low (u := pos (w 0) φ y - (j + 1 : ℕ)) (v := lvl (w 0) φ y) (ex := pos (w 0) φ (w (j + 1)) - (j + 1 : ℕ))
      (y := lvl (w 0) φ (w (j + 1))) (H := ht + δ) x2 y2 (by linarith) (by linarith) hv (by linarith)
    rw [ori_pos_lvl (w 0) φ, ori_pos_lvl (w 0) φ, inner_pos_lvl (w 0) φ, inner_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast at this ⊢
    refine lt_of_lt_of_eq this ?_
    ring
  · obtain ⟨a, i, h1, -, -, -, rfl⟩ := mem_rows.1 hy
    have hcase : ((-(((i : ℝ) - 1) * ht) = 0 ∧ 1 ≤ |(a : ℝ) + i / 2 - (j + 1 : ℕ)|) ∨ -(((i : ℝ) - 1) * ht) ≤ -0.866) := by
      rcases h1.eq_or_lt with rfl | hi
      · left
        have n1 : a ≠ j := fun h0 => hyb (by rw [h0])
        have n2 : a ≠ j + 1 := fun h0 => hya (by rw [h0]; push_cast; rfl)
        refine ⟨by simp, ?_⟩
        push_cast
        rcases (show a ≤ j - 1 ∨ (j : ℤ) + 2 ≤ a by omega) with h5 | h5
        · have h5 : (a : ℝ) ≤ j - 1 := by exact_mod_cast h5
          rw [abs_of_neg (by linarith)]
          linarith
        · have h5 : (j : ℝ) + 2 ≤ a := by exact_mod_cast h5
          rw [abs_of_pos (by linarith)]
          linarith
      · right
        have : (2 : ℝ) ≤ i := by exact_mod_cast (show (2 : ℤ) ≤ i by omega)
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (i : ℝ) - 1 by linarith) ht_pos.le
        linarith
    have := down_num_row (u := (a : ℝ) + i / 2 - (j + 1 : ℕ)) (s := -(((i : ℝ) - 1) * ht)) (ex := pos (w 0) φ (w (j + 1)) - (j + 1 : ℕ))
      (y := lvl (w 0) φ (w (j + 1))) (H := ht + δ) y2 (by linarith) hcase
    rw [ori_pos_lvl (w 0) φ, ori_pos_lvl (w 0) φ, inner_pos_lvl (w 0) φ, inner_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt,
      pos_rowPt, lvl_rowPt]
    push_cast at this ⊢
    refine lt_of_lt_of_eq this ?_
    ring

/-- **The unit triangles between two rows, pointing up.** -/
theorem latUp_mem (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯) {a i : ℤ}
    (h1 : 1 ≤ i) (h2 : i + 1 ≤ J) (h3 : 0 ≤ 2 * a + i) (h4 : 2 * a + i + 2 ≤ 2 * N) :
    0 < ori (rowPt (w 0) φ δ a i) (rowPt (w 0) φ δ (a + 1) i) (rowPt (w 0) φ δ a (i + 1)) ∧
      tri3 (rowPt (w 0) φ δ a i) (rowPt (w 0) φ δ (a + 1) i) (rowPt (w 0) φ δ a (i + 1)) ∈ 𝒯 ∧
      exF (tri3 (rowPt (w 0) φ δ a i) (rowPt (w 0) φ δ (a + 1) i) (rowPt (w 0) φ δ a (i + 1))) = 0 := by
  have hh1 := ht_gt
  have hK : ori (rowPt (w 0) φ δ a i) (rowPt (w 0) φ δ (a + 1) i) (rowPt (w 0) φ δ a (i + 1)) = ht := by
    rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast
    ring
  have hK0 : 0 < ori (rowPt (w 0) φ δ a i) (rowPt (w 0) φ δ (a + 1) i) (rowPt (w 0) φ δ a (i + 1)) := by rw [hK]; exact ht_pos
  refine ⟨hK0, ?_, by rw [exF_tri3 hK0, hK]; ring⟩
  refine mem_of_strict hd hK0 (h.rowPt_mem_laid h1 (by omega) h3 (by omega)) (h.rowPt_mem_laid h1 (by omega) (by omega) (by omega))
    (h.rowPt_mem_laid (by omega) h2 (by omega) (by omega)) fun y hy hya hyb hyc => ?_
  have hM : (inner ℝ (rowPt (w 0) φ δ a i - rowPt (w 0) φ δ a (i + 1)) (rowPt (w 0) φ δ (a + 1) i - rowPt (w 0) φ δ a (i + 1)) : ℝ) = 1 / 2 := by
    rw [inner_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast
    linear_combination ht_sq
  rw [hK, hM, inner_pos_lvl (w 0) φ, ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
  rcases mem_laid.1 hy with hy | hy
  · have hv := h.top y hy
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right hi ht_pos.le
    have := lat_num_low (u := pos (w 0) φ y - (a + i / 2 + 1 / 2)) (s := lvl (w 0) φ y - (i * ht + δ)) (Or.inl (by nlinarith))
    push_cast
    refine lt_of_lt_of_eq this ?_
    ring
  · obtain ⟨a', i', -, -, -, -, rfl⟩ := mem_rows.1 hy
    have := lat_num_row (m := a' - a) (k := i' - i) (u := (a' : ℝ) + i' / 2 - (a + i / 2 + 1 / 2)) (by push_cast; ring)
      (fun hc => hya (by rw [show a' = a by omega, show i' = i by omega]))
      (fun hc => hyb (by rw [show a' = a + 1 by omega, show i' = i by omega]))
      (fun hc => hyc (by rw [show a' = a by omega, show i' = i + 1 by omega]))
    rw [pos_rowPt, lvl_rowPt]
    push_cast at this ⊢
    refine lt_of_lt_of_eq this ?_
    ring

/-- **The unit triangles between two rows, pointing down.** -/
theorem latDown_mem (h : Flat A w N φ δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (hd : IsDelaunay (laid A (w 0) φ δ N J) 𝒯) {a i : ℤ}
    (h1 : 1 ≤ i) (h2 : i + 1 ≤ J) (h3 : 0 ≤ 2 * a + i + 1) (h4 : 2 * a + i + 3 ≤ 2 * N) :
    0 < ori (rowPt (w 0) φ δ (a + 1) (i + 1)) (rowPt (w 0) φ δ a (i + 1)) (rowPt (w 0) φ δ (a + 1) i) ∧
      tri3 (rowPt (w 0) φ δ (a + 1) (i + 1)) (rowPt (w 0) φ δ a (i + 1)) (rowPt (w 0) φ δ (a + 1) i) ∈ 𝒯 ∧
      exF (tri3 (rowPt (w 0) φ δ (a + 1) (i + 1)) (rowPt (w 0) φ δ a (i + 1)) (rowPt (w 0) φ δ (a + 1) i)) = 0 := by
  have hh1 := ht_gt
  have hK : ori (rowPt (w 0) φ δ (a + 1) (i + 1)) (rowPt (w 0) φ δ a (i + 1)) (rowPt (w 0) φ δ (a + 1) i) = ht := by
    rw [ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast
    ring
  have hK0 : 0 < ori (rowPt (w 0) φ δ (a + 1) (i + 1)) (rowPt (w 0) φ δ a (i + 1)) (rowPt (w 0) φ δ (a + 1) i) := by rw [hK]; exact ht_pos
  refine ⟨hK0, ?_, by rw [exF_tri3 hK0, hK]; ring⟩
  refine mem_of_strict hd hK0 (h.rowPt_mem_laid (by omega) h2 (by omega) (by omega)) (h.rowPt_mem_laid (by omega) h2 (by omega) (by omega))
    (h.rowPt_mem_laid h1 (by omega) (by omega) (by omega)) fun y hy hya hyb hyc => ?_
  have hM : (inner ℝ (rowPt (w 0) φ δ (a + 1) (i + 1) - rowPt (w 0) φ δ (a + 1) i) (rowPt (w 0) φ δ a (i + 1) - rowPt (w 0) φ δ (a + 1) i) : ℝ)
      = 1 / 2 := by
    rw [inner_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
    push_cast
    linear_combination ht_sq
  rw [hK, hM, inner_pos_lvl (w 0) φ, ori_pos_lvl (w 0) φ, pos_rowPt, lvl_rowPt, pos_rowPt, lvl_rowPt]
  rcases mem_laid.1 hy with hy | hy
  · have hv := h.top y hy
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right hi ht_pos.le
    have := lat_num_low (u := pos (w 0) φ y - (a + i / 2 + 1)) (s := (i + 1) * ht + δ - lvl (w 0) φ y) (Or.inr (by nlinarith))
    push_cast
    refine lt_of_lt_of_eq this ?_
    ring
  · obtain ⟨a', i', -, -, -, -, rfl⟩ := mem_rows.1 hy
    have := lat_num_row (m := a + 1 - a') (k := i + 1 - i') (u := (a : ℝ) + i / 2 + 1 - (a' + i' / 2)) (by push_cast; ring)
      (fun hc => hya (by rw [show a' = a + 1 by omega, show i' = i + 1 by omega]))
      (fun hc => hyb (by rw [show a' = a by omega, show i' = i + 1 by omega]))
      (fun hc => hyc (by rw [show a' = a + 1 by omega, show i' = i by omega]))
    rw [pos_rowPt, lvl_rowPt]
    push_cast at this ⊢
    refine lt_of_lt_of_eq this ?_
    ring

end Flat

end

end E99Hoop.Rows
