import E99Hoop.Cut.Good
import E99Hoop.Interfaces.Prices
import E99Hoop.Delaunay.Exist

/-!
# Laying rows over the rim 1: the profile of a flat run (Lean push HCUT, repair G2 of referee sk293)

A run of unit sides whose vertices lie within `δ²` of its chord. In the frame of the chord (position along it, level outwards):
* `Prof.pos_near`: the `j`-th vertex has its position in `[j - 5δ⁴, j]`, however long the run is (the slopes are monotone, so the `j`-th side
  from an end has slope at most about `δ²/j`, and the sum of `1 - cos` converges);
* `Prof.below`: every point below the lines of all sides has level at most `δ²`, also beyond the ends;
* `Flat`, `flat_of_run`: both for a run in the sense of `IsRun`.
The vertices are read from left to right, with the set below: the reverse of the counterclockwise order.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Rows

noncomputable section

/- ### Coordinates -/

theorem ori_pos_lvl (z₀ : ℝ²) (φ : ℝ) (a b z : ℝ²) : ori a b z =
    (pos z₀ φ b - pos z₀ φ a) * (lvl z₀ φ z - lvl z₀ φ a) - (lvl z₀ φ b - lvl z₀ φ a) * (pos z₀ φ z - pos z₀ φ a) := by
  rw [pos_sub, pos_sub, lvl_sub, lvl_sub, ori_eq]
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.sub_apply]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination -((b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0)) * h

theorem pos_self (z₀ : ℝ²) (φ : ℝ) : pos z₀ φ z₀ = 0 := by rw [pos, sub_self, inner_zero_left]
theorem lvl_self (z₀ : ℝ²) (φ : ℝ) : lvl z₀ φ z₀ = 0 := by rw [lvl, sub_self, inner_zero_left]

/- ### Sums of inverse squares -/

theorem sum_inv_sq_le (n : ℕ) : ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  cases n with
  | zero => norm_num
  | succ n =>
    have := h n
    have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem sum_inv_sq_reflect_le {n k : ℕ} (hk : k ≤ n) : ∑ j ∈ Finset.range k, 1 / ((n : ℝ) - j) ^ 2 ≤ 2 := by
  have h1 : ∑ j ∈ Finset.range k, 1 / ((n : ℝ) - j) ^ 2 ≤ ∑ j ∈ Finset.range n, 1 / ((n : ℝ) - j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ => by positivity
  have h2 : ∑ j ∈ Finset.range n, 1 / ((n : ℝ) - j) ^ 2 = ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [this]
    congr 2
    ring
  rw [h2] at h1
  exact h1.trans (sum_inv_sq_le n)

/- ### The profile in numbers -/

/-- A concave path of `N` unit steps to the right, from level 0 to level 0, with levels between `-ε` and `ε`. -/
structure Prof (x y : ℕ → ℝ) (N : ℕ) (ε : ℝ) : Prop where
  one : 1 ≤ N
  eps : ε ≤ 1 / 100
  x0 : x 0 = 0
  y0 : y 0 = 0
  yN : y N = 0
  step : ∀ j < N, (x (j + 1) - x j) ^ 2 + (y (j + 1) - y j) ^ 2 = 1
  near : ∀ j ≤ N, |y j| ≤ ε
  fwd : ∀ j < N, 0 < x (j + 1) - x j
  conc : ∀ j, j + 1 < N → (x (j + 1) - x j) * (y (j + 2) - y (j + 1)) ≤ (y (j + 1) - y j) * (x (j + 2) - x (j + 1))

namespace Prof

variable {x y : ℕ → ℝ} {N : ℕ} {ε : ℝ}

/-- The slope of the `j`-th side. -/
def m (x y : ℕ → ℝ) (j : ℕ) : ℝ := (y (j + 1) - y j) / (x (j + 1) - x j)

theorem dy (h : Prof x y N ε) {j : ℕ} (hj : j < N) : y (j + 1) - y j = m x y j * (x (j + 1) - x j) := by
  rw [m, div_mul_cancel₀ _ (h.fwd j hj).ne']

theorem eps0 (h : Prof x y N ε) : 0 ≤ ε := (abs_nonneg _).trans (h.near 0 (Nat.zero_le _))

theorem dx_le (h : Prof x y N ε) {j : ℕ} (hj : j < N) : x (j + 1) - x j ≤ 1 := by
  nlinarith [h.step j hj, h.fwd j hj, sq_nonneg (y (j + 1) - y j)]

theorem le_dx (h : Prof x y N ε) {j : ℕ} (hj : j < N) : 0.99 ≤ x (j + 1) - x j := by
  have h1 := abs_le.1 (h.near j hj.le)
  have h2 := abs_le.1 (h.near (j + 1) hj)
  have h3 := h.eps
  have h4 : (y (j + 1) - y j) ^ 2 ≤ 0.02 ^ 2 := sq_le_sq' (by linarith [h1.1, h1.2, h2.1, h2.2]) (by linarith [h1.1, h1.2, h2.1, h2.2])
  nlinarith [h.step j hj, h.fwd j hj]

theorem anti (h : Prof x y N ε) {i j : ℕ} (hij : i ≤ j) (hj : j < N) : m x y j ≤ m x y i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine le_trans ?_ (ih (by omega))
    rw [m, m, div_le_div_iff₀ (h.fwd _ hj) (h.fwd _ (by omega))]
    have := h.conc j hj
    rw [show j + 1 + 1 = j + 2 by ring]
    linarith

/-- A side that goes up is flat, seen from the left end. -/
theorem slope_le (h : Prof x y N ε) {j : ℕ} (hj : j < N) (h0 : 0 ≤ m x y j) : ((j : ℝ) + 1) * (0.99 * m x y j) ≤ y (j + 1) := by
  have key : ∀ k ≤ j + 1, (k : ℝ) * (0.99 * m x y j) ≤ y k := by
    intro k
    induction k with
    | zero => intro _; rw [h.y0]; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h.dy (j := k) (by omega)
      have h3 := h.anti (i := k) (j := j) (by omega) hj
      have h4 := h.le_dx (j := k) (by omega)
      have h5 : 0.99 * m x y j ≤ m x y k * (x (k + 1) - x k) := by nlinarith
      push_cast
      linarith
  have := key (j + 1) le_rfl
  push_cast at this
  exact this

/-- A side that goes down is flat, seen from the right end. -/
theorem le_slope (h : Prof x y N ε) {j : ℕ} (hj : j < N) (h0 : m x y j ≤ 0) : -y j ≤ ((N : ℝ) - j) * (0.99 * m x y j) := by
  have key : ∀ k, j ≤ k → k ≤ N → y k ≤ y j + ((k : ℝ) - j) * (0.99 * m x y j) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; simp
    | succ k hjk ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h.dy (j := k) (by omega)
      have h3 := h.anti (i := j) (j := k) hjk (by omega)
      have h4 := h.le_dx (j := k) (by omega)
      have h5 : m x y k * (x (k + 1) - x k) ≤ 0.99 * m x y j := by nlinarith
      push_cast
      linarith
  have := key N hj.le le_rfl
  rw [h.yN] at this
  linarith

theorem slope_sq (h : Prof x y N ε) {j : ℕ} (hj : j < N) :
    (m x y j) ^ 2 ≤ 1.05 * ε ^ 2 * (1 / ((j : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) - j) ^ 2) := by
  have hjN : (0 : ℝ) < (N : ℝ) - j := sub_pos.2 (by exact_mod_cast hj)
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have a1 : 0 ≤ 1.05 * ε ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by positivity
  have a2 : 0 ≤ 1.05 * ε ^ 2 * (1 / ((N : ℝ) - j) ^ 2) := by positivity
  have key : ∀ t : ℝ, 0 < t → ∀ u : ℝ, 0 ≤ u → t * (0.99 * u) ≤ ε → u ^ 2 ≤ 1.05 * ε ^ 2 * (1 / t ^ 2) := by
    intro t ht u hu h1
    have h2 : (t * (0.99 * u)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]
  rw [mul_add]
  rcases le_total 0 (m x y j) with h0 | h0
  · have h1 := (h.slope_le hj h0).trans ((le_abs_self _).trans (h.near (j + 1) hj))
    linarith [key _ hj1 _ h0 h1]
  · have h1 := h.le_slope hj h0
    have h2 := (le_abs_self _).trans (h.near j hj.le)
    have h3 := key _ hjN (-m x y j) (by linarith) (by linarith)
    rw [neg_sq] at h3
    linarith

theorem pos_le (h : Prof x y N ε) {k : ℕ} (hk : k ≤ N) : x k ≤ k := by
  induction k with
  | zero => rw [h.x0]; simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := h.dx_le (j := k) (by omega)
    push_cast
    linarith

/-- **The vertices follow a unit row,** with an error that doesn't grow with the length. -/
theorem le_pos (h : Prof x y N ε) {k : ℕ} (hk : k ≤ N) : (k : ℝ) - 5 * ε ^ 2 ≤ x k := by
  have h1 : ∀ k ≤ N, (k : ℝ) - x k ≤ ∑ j ∈ Finset.range k, 1.05 * ε ^ 2 * (1 / ((j : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) - j) ^ 2) := by
    intro k
    induction k with
    | zero => intro _; rw [h.x0]; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have h2 := ih (by omega)
      have h3 := h.slope_sq (j := k) (by omega)
      have h4 := h.step k (by omega)
      have h5 := h.fwd k (by omega)
      have h6 := h.dx_le (j := k) (by omega)
      rw [h.dy (j := k) (by omega)] at h4
      have h7 : 1 - (x (k + 1) - x k) ≤ m x y k ^ 2 := by
        have : (m x y k * (x (k + 1) - x k)) ^ 2 ≤ m x y k ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h5.le h6)
        nlinarith
      push_cast
      linarith
  have h2 := h1 k hk
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  have h3 := sum_inv_sq_le k
  have h4 := sum_inv_sq_reflect_le hk
  have h5 : 1.05 * ε ^ 2 * (∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2 + ∑ j ∈ Finset.range k, 1 / ((N : ℝ) - j) ^ 2) ≤ 1.05 * ε ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [sq_nonneg ε]

/-- **A point below the lines of all sides has level at most `ε`,** also beyond the ends. -/
theorem below (h : Prof x y N ε) {X Y : ℝ} (hb : ∀ j < N, (x (j + 1) - x j) * (Y - y j) ≤ (y (j + 1) - y j) * (X - x j)) : Y ≤ ε := by
  have hN := h.one
  have hline : ∀ j < N, Y ≤ y j + m x y j * (X - x j) := by
    intro j hj
    have h1 := hb j hj
    rw [h.dy hj] at h1
    have h2 := h.fwd j hj
    have h3 : (x (j + 1) - x j) * (Y - y j) ≤ (x (j + 1) - x j) * (m x y j * (X - x j)) := by linarith
    linarith [le_of_mul_le_mul_left h3 h2]
  -- the last side doesn't go up, the first one doesn't go down
  have hlast : m x y (N - 1) ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have h1 := h.slope_le (j := N - 1) (by omega) hc.le
    rw [show N - 1 + 1 = N by omega, h.yN] at h1
    have : (0 : ℝ) < (((N - 1 : ℕ) : ℝ) + 1) * (0.99 * m x y (N - 1)) := by positivity
    linarith
  have hfirst : 0 ≤ m x y 0 := by
    by_contra hc
    rw [not_le] at hc
    have h1 := h.le_slope (j := 0) (by omega) hc.le
    rw [h.y0] at h1
    have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have : (N : ℝ) * (0.99 * m x y 0) < 0 := mul_neg_of_pos_of_neg hN' (by linarith)
    simp only [Nat.cast_zero, sub_zero, neg_zero] at h1
    linarith
  classical
  have hex : ∃ j, j < N ∧ m x y j ≤ 0 := ⟨N - 1, by omega, hlast⟩
  obtain ⟨hj, hmj⟩ := Nat.find_spec hex
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hmj hmin
  have hy := (le_abs_self _).trans (h.near j hj.le)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h1 := hline 0 hj
    rw [le_antisymm hmj hfirst, zero_mul] at h1
    linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : 0 < m x y i := by
      by_contra hc
      exact hmin i (by omega) ⟨by omega, not_lt.1 hc⟩
    rcases le_total (x (i + 1)) X with hX | hX
    · have h1 := hline (i + 1) hj
      have h2 : m x y (i + 1) * (X - x (i + 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmj (by linarith)
      linarith
    · have h1 := hline i (by omega)
      have h2 := h.dy (j := i) (by omega)
      have h3 : m x y i * (X - x (i + 1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hi.le (by linarith)
      linarith

end Prof

/- ### The run -/

/-- **A flat run, read from left to right with the set below.** `w 0, …, w N` are points of `A` with unit steps, `A` lies below every side, the `j`-th vertex
is within `δ²` of the point `j` of the chord in position and in level, and no point of `A` has level over `δ²`. -/
structure Flat (A : Finset ℝ²) (w : ℕ → ℝ²) (N : ℕ) (φ δ : ℝ) : Prop where
  sep : Sep (A : Set ℝ²)
  mem : ∀ j ≤ N, w j ∈ A
  side : ∀ j < N, dist (w j) (w (j + 1)) = 1
  right : ∀ j < N, ∀ p ∈ A, ori (w j) (w (j + 1)) p ≤ 0
  px : ∀ j ≤ N, |pos (w 0) φ (w j) - j| ≤ δ ^ 2
  py : ∀ j ≤ N, |lvl (w 0) φ (w j)| ≤ δ ^ 2
  top : ∀ p ∈ A, lvl (w 0) φ p ≤ δ ^ 2

theorem turn_num {p q : ℝ} (hn : p * q ≤ 0) (h1 : 0.99 ≤ p ^ 2) (h2 : 0.99 ≤ q ^ 2) : p * q ≤ -0.98 := by
  have h3 : 0.99 * 0.99 ≤ p ^ 2 * q ^ 2 := mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
  rw [← mul_pow] at h3
  by_contra hc
  rw [not_le] at hc
  have h4 : (p * q) ^ 2 ≤ 0.98 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-- A unit step along a nearly horizontal line that turns back comes back to its start, which is impossible at the boundary of a set with inner points. -/
theorem no_turn_back {A : Finset ℝ²} (hs : Sep (A : Set ℝ²)) (hi : (interior (convexHull ℝ (A : Set ℝ²))).Nonempty) {a b c z₀ : ℝ²} {φ : ℝ}
    (ha : a ∈ A) (hc : c ∈ A) (hab : dist a b = 1) (hbc : dist b c = 1) (h1 : ∀ p ∈ A, ori a b p ≤ 0) (h2 : ∀ p ∈ A, ori b c p ≤ 0)
    (ya : |lvl z₀ φ a| ≤ 1 / 100) (yb : |lvl z₀ φ b| ≤ 1 / 100) (yc : |lvl z₀ φ c| ≤ 1 / 100) :
    0 < (pos z₀ φ b - pos z₀ φ a) * (pos z₀ φ c - pos z₀ φ b) := by
  have e1 := dist_sq_pos_lvl z₀ φ b a
  have e2 := dist_sq_pos_lvl z₀ φ c b
  have e3 := dist_sq_pos_lvl z₀ φ a c
  rw [dist_comm, hab] at e1
  rw [dist_comm, hbc] at e2
  rw [abs_le] at ya yb yc
  set p := pos z₀ φ b - pos z₀ φ a with hp
  set q := pos z₀ φ c - pos z₀ φ b with hq
  have k1 : (lvl z₀ φ b - lvl z₀ φ a) ^ 2 ≤ 0.02 ^ 2 := sq_le_sq' (by linarith [ya.2, yb.1]) (by linarith [ya.1, yb.2])
  have k2 : (lvl z₀ φ c - lvl z₀ φ b) ^ 2 ≤ 0.02 ^ 2 := sq_le_sq' (by linarith [yb.2, yc.1]) (by linarith [yb.1, yc.2])
  have k3 : (lvl z₀ φ a - lvl z₀ φ c) ^ 2 ≤ 0.02 ^ 2 := sq_le_sq' (by linarith [ya.1, yc.2]) (by linarith [ya.2, yc.1])
  by_contra hn
  rw [not_lt] at hn
  have e4 : pos z₀ φ a - pos z₀ φ c = -(p + q) := by rw [hp, hq]; ring
  have p1 : 0.99 ≤ p ^ 2 := by nlinarith
  have q1 : 0.99 ≤ q ^ 2 := by nlinarith
  have p2 : p ^ 2 ≤ 1 := by linarith [sq_nonneg (lvl z₀ φ b - lvl z₀ φ a)]
  have q2 : q ^ 2 ≤ 1 := by linarith [sq_nonneg (lvl z₀ φ c - lvl z₀ φ b)]
  have hpq : p * q ≤ -0.98 := turn_num hn p1 q1
  have hd : dist a c < 1 := by
    have h5 : (p + q) ^ 2 ≤ 0.04 := by
      have : (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
      linarith
    have h6 : dist a c ^ 2 < 1 := by
      rw [e3, e4, neg_sq]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
  have hac := hs.eq_of_dist_lt (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hc) hd
  subst hac
  obtain ⟨z, hz⟩ := hi
  have hne : b ≠ a := by
    rintro rfl
    rw [dist_self] at hab
    exact zero_ne_one hab
  have h3 : ∀ z ∈ convexHull ℝ (A : Set ℝ²), 0 ≤ ori b a z := by
    refine fun z hz => (convexHull_min (fun p hp => ?_) (convex_ori_nonneg b a)) hz
    change 0 ≤ ori b a p
    rw [ori_swap, neg_nonneg]
    exact h1 p hp
  have h4 := ori_pos_of_mem_interior hne h3 hz
  have h5 : z ∈ {z | ori b a z ≤ 0} := convexHull_min (fun p hp => h2 p hp) (convex_ori_nonpos b a) (interior_subset hz)
  exact absurd h4 (not_lt.2 h5)

/-- **A run within `δ²` of its chord is flat** in the frame of the chord; the vertices are read backwards. -/
theorem flat_of_run {A : Finset ℝ²} {v : ℕ → ℝ²} {N : ℕ} {β d δ : ℝ} (hs : Sep (A : Set ℝ²))
    (hi : (interior (convexHull ℝ (A : Set ℝ²))).Nonempty) (hr : IsRun A v N) (hN : 1 ≤ N) (hd : 0 < d) (hv : v N - v 0 = d • e β)
    (hb : ∀ j ≤ N, |cross (e β) (v j - v 0)| ≤ δ ^ 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10) : Flat A (fun j => v (N - j)) N (β + π) δ := by
  set w : ℕ → ℝ² := fun j => v (N - j) with hw
  have hw0 : w 0 = v N := by simp [hw]
  have hwN : w N = v 0 := by simp [hw]
  have hε : δ ^ 2 ≤ 1 / 100 := by nlinarith
  have hsucc : ∀ j < N, w j = v (N - (j + 1) + 1) := fun j hj => by
    change v (N - j) = _
    rw [show N - (j + 1) + 1 = N - j by omega]
  have hmem : ∀ j ≤ N, w j ∈ A := fun j _ => hr.1 _ (Nat.sub_le _ _)
  have hside : ∀ j < N, dist (w j) (w (j + 1)) = 1 := fun j hj => by
    rw [hsucc j hj, dist_comm]
    exact (hr.2 _ (by omega)).1
  have hright : ∀ j < N, ∀ p ∈ A, ori (w j) (w (j + 1)) p ≤ 0 := fun j hj p hp => by
    rw [ori_swap, hsucc j hj, neg_nonpos]
    exact (hr.2 (N - (j + 1)) (by omega)).2 p hp
  have hlvl : ∀ z, lvl (w 0) (β + π) z = -cross (e β) (z - v 0) := by
    intro z
    rw [lvl, hw0, show β + π + π / 2 = (β + π / 2) + π by ring, e_add_pi, ← J_e, inner_neg_right, real_inner_comm, inner_J_left,
      show z - v N = (z - v 0) - (v N - v 0) by abel, hv]
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpy : ∀ j ≤ N, |lvl (w 0) (β + π) (w j)| ≤ δ ^ 2 := fun j _ => by
    rw [hlvl, abs_neg]
    exact hb _ (Nat.sub_le _ _)
  have hpy' : ∀ j ≤ N, |lvl (w 0) (β + π) (w j)| ≤ 1 / 100 := fun j hj => (hpy j hj).trans hε
  have hyN : lvl (w 0) (β + π) (w N) = 0 := by rw [hlvl, hwN, sub_self]; simp [cross]
  have hxN : pos (w 0) (β + π) (w N) = d := by
    rw [pos, hw0, hwN, e_add_pi, inner_neg_right, ← inner_neg_left, neg_sub, hv, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e]
    ring
  -- all steps go to the right
  have hturn : ∀ j, j + 1 < N → 0 < (pos (w 0) (β + π) (w (j + 1)) - pos (w 0) (β + π) (w j)) *
      (pos (w 0) (β + π) (w (j + 2)) - pos (w 0) (β + π) (w (j + 1))) := fun j hj =>
    no_turn_back hs hi (hmem j (by omega)) (hmem (j + 2) (by omega)) (hside j (by omega)) (hside (j + 1) hj) (hright j (by omega))
      (hright (j + 1) hj) (hpy' j (by omega)) (hpy' (j + 1) (by omega)) (hpy' (j + 2) (by omega))
  have hfwd : ∀ j < N, 0 < pos (w 0) (β + π) (w (j + 1)) - pos (w 0) (β + π) (w j) := by
    have h0 : 0 < pos (w 0) (β + π) (w (0 + 1)) - pos (w 0) (β + π) (w 0) := by
      by_contra hc
      rw [not_lt] at hc
      have h1 : ∀ j < N, pos (w 0) (β + π) (w (j + 1)) - pos (w 0) (β + π) (w j) ≤ 0 := by
        intro j
        induction j with
        | zero => intro _; exact hc
        | succ j ih =>
          intro hj
          by_contra hc'
          rw [not_le] at hc'
          exact absurd (hturn j hj) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (ih (by omega)) hc'.le))
      have h2 : ∀ j ≤ N, pos (w 0) (β + π) (w j) ≤ 0 := by
        intro j
        induction j with
        | zero => intro _; rw [pos_self]
        | succ j ih =>
          intro hj
          linarith [ih (by omega), h1 j (by omega)]
      linarith [h2 N le_rfl]
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj
      by_contra hc
      exact absurd (hturn j hj) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (ih (by omega)).le (not_lt.1 hc)))
  have hP : Prof (fun j => pos (w 0) (β + π) (w j)) (fun j => lvl (w 0) (β + π) (w j)) N (δ ^ 2) :=
    { one := hN
      eps := hε
      x0 := pos_self _ _
      y0 := lvl_self _ _
      yN := hyN
      step := fun j hj => by rw [← dist_sq_pos_lvl, dist_comm, hside j hj, one_pow]
      near := hpy
      fwd := hfwd
      conc := fun j hj => by
        have := hright j (by omega) _ (hmem (j + 2) (by omega))
        rw [ori_pos_lvl (w 0) (β + π)] at this
        linarith }
  refine ⟨hs, hmem, hside, hright, fun j hj => abs_le.2 ⟨?_, ?_⟩, hpy, fun p hp => hP.below (X := pos (w 0) (β + π) p) fun j hj => ?_⟩
  · have h1 := hP.le_pos hj
    have h2 : 5 * (δ ^ 2) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
    linarith
  · have h1 := hP.pos_le hj
    linarith [sq_nonneg δ]
  · have := hright j hj p hp
    rw [ori_pos_lvl (w 0) (β + π)] at this
    linarith

end

end E99Hoop.Rows
