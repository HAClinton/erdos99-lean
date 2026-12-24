import E99Hoop.RimThirty.Tilted
import E99Hoop.RimThirty.RimAt
import E99Hoop.Block.Exists
import E99Hoop.Block.Calib
import E99Hoop.Block.Geo

/-!
# Case (H) near tilt 30° (Lean push HG)

**`blockRun30 : BoxPrice 0.2044 → PairFloor 0.2044 → RimOther 0.2044 → BlockRun30`** (with (9.2) and (9.1) for `c_*`): runs whose length is comparable with `√D`.

If it fails, there is a sequence of runs with `D → ∞`, too cheap by `ε N`. Its limit block (`blockExists_of`, push HBLK) is calibrated with the multiples `co j` of `m₀ ν`, `ν` the
outer normal, `m₀ = c_* - ε/4`: 1 on the class `p` of the strips, 0 on the classes along the sides, 1/2 on all others. The prices:
* the rim over `p`: `rim_at`; over a class along the sides nothing; over another one `b ≥ m₀/2` (`RimOther b`);
* a boundary between `p` and a class along the sides: `pair_price` (`tilted_price`, with `BoxPrice` on small boxes); every other jump is at most `m₀/2`, and `PairFloor b` pays it.

Difference from the text: 9.9 proves this case with vertical slices and Vitali's theorem, not with a calibration; that argument isn't checked here. `ι` is small against `ε`, so the
errors of the calibration are absorbed directly. The cleanness of the strip isn't used.
Rows proposed (the registry holds the reviewed verdict): none of its own; `GAINR:RIM`, case (H).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace RimThirty

open Rim Block

noncomputable section

/-- A subsequence along which the lengths and the directions converge. -/
theorem exists_sub (q u : ℕ → ℝ) {lo hi : ℝ} (h : ∀ n, q n ∈ Set.Icc lo hi) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ lam ∈ Set.Icc lo hi, ∃ φ : ℝ,
    Tendsto (q ∘ ψ) atTop (𝓝 lam) ∧ Tendsto (fun n => e (u (ψ n))) atTop (𝓝 (e φ)) := by
  have hc : IsCompact (Set.Icc lo hi ×ˢ Metric.sphere (0 : ℝ²) 1) := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨⟨lam, w⟩, ⟨h1, h2⟩, ψ, hψ, h3⟩ := hc.tendsto_subseq (x := fun n => (q n, e (u n))) fun n => ⟨h n, by simp [norm_e]⟩
  obtain ⟨φ, -, hφ⟩ := exists_e_eq (v := w) (by simpa using h2)
  rw [nhds_prod_eq] at h3
  refine ⟨ψ, hψ, lam, h1, φ, h3.fst, ?_⟩
  rw [← hφ]
  exact h3.snd

/-- **A boundary between the class of the strips and a class along the sides**, for either order of the two. -/
theorem pair_price {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) (hpf : Box.PairFloor 0.2044) {κ ϑ η₂ η c L xB m₀ : ℝ} (hB : BoxBound κ ϑ η₂ η c L xB) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 < η) (hm : 0 ≤ m₀) (hmc : m₀ ≤ c) (hmb : m₀ ≤ 2 * 0.2044)
    (htilt : ∀ n, tiltDist (S.β n - θ n) (π / 6) ≤ xB) {j : B.K.ι} (hj : S.Along (B.K.dir j)) (hpj : j ≠ B.p) {x v : ℝ²} (hx : x ∈ S.G ι) (hv : v ≠ 0)
    (hflat : Dens.FlatAt (B.μ.restrict (S.G ι)) x v) (hp : Dens.FillsHalf (B.K.E B.p) x (-v)) (hjf : Dens.FillsHalf (B.K.E j) x v) :
    m₀ * (inner ℝ v S.ν : ℝ) ≤ 1 := by
  have hR0 : ∀ᶠ n in atTop, 0 ≤ S.R n := Eventually.of_forall fun n => (Ge.R_pos S n).le
  choose xs x1 x2 using fun n => exists_x (htilt n) (show |S.β n - S.β n| ≤ 0 by simp)
  have hdir : Tendsto (fun n => e (S.β n - π)) atTop (𝓝 (e S.φ)) := by
    refine S.dir.congr fun n => ?_
    change e (S.β n + π) = e (S.β n - π)
    rw [← e_add_two_pi (S.β n - π)]
    congr 1
    ring
  have hdP : Limit.Near S.R (B.K.dir j) fun n => S.β n - π := by
    obtain ⟨C, hC⟩ := hj
    refine ⟨C, hC.mono fun n hn => ?_⟩
    change S.R n * tiltDist (B.K.dir j n) (S.β n - π) ≤ C
    rwa [show S.β n - π = S.β n + ((-3 : ℤ) : ℝ) * (π / 3) by push_cast; ring, tiltDist_comm, tiltDist_add_int, tiltDist_comm]
  have hdL : Limit.Near S.R (B.K.dir B.p) fun n => S.β n - π + π / 6 + xs n := by
    refine Limit.Near.trans hR0 B.near ⟨0, Eventually.of_forall fun n => ?_⟩
    rw [x2 n, mul_zero]
  refine tilted_price Box.sideFits hpf B.lim B.K hpj hx hv hdir hdP hdL hflat hp hjf hκ hκ1 hϑ hη₂ hη hm hmb fun ρ hρ => ?_
  filter_upwards [Ge.ev_R S (max 1 L / ρ)] with n hn a hg
  rw [div_le_iff₀ hρ] at hn
  have hℓ : 0 ≤ S.R n * ρ := by linarith [le_max_left 1 L]
  exact (mul_le_mul_of_nonneg_right hmc hℓ).trans
    (hB _ _ a _ _ _ (xs n) (B.lim.sep n) (B.lim.del n) ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) (by linarith [x1 n]) hg).le

set_option maxHeartbeats 2000000 in
/-- **The limit block of runs near 30° costs at least `c_* - ε`** per unit of length. -/
theorem block_cost {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) (hpf : Box.PairFloor 0.2044) (hro : RimOther 0.2044) (hu : CStarUpper) {ε ιb ϑ η₂ η L xB CC ηc : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hεc : ε ≤ cStar) (hιb : ιb = ε / 200) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 < η) (hxB : 0 < xB)
    (hB : BoxBound (ιb / 2) ϑ η₂ η (cStar - ε / 8) L xB) (htilt : ∀ n, tiltDist (S.β n - θ n) (π / 6) ≤ xB / 4) (hι : 0 < ι) (hι1 : ι ≤ 1 / 100) (hηc : 0 < ηc)
    (hcal : ∀ (S : Runs) (ι η m₀ q err : ℝ) (μ : Measure ℝ²) [IsFiniteMeasure μ] {J : Type} [Countable J] (E : J → Set ℝ²) (p : J) (co : J → ℝ) (v : ℝ²),
      0 < ι → ι ≤ 1 / 100 → 0 < η → 0 ≤ m₀ → 1 ≤ q → 0 ≤ err → Dens.IsPartition (S.G ι) E → (∃ C' : ℝ, 0 ≤ C' ∧ Dens.Iso (S.G ι) (μ.restrict (S.G ι)) E C') →
      volume.real (S.strip ι \ E p) ≤ η * ι * S.lam ^ 2 → (∀ i, 0 ≤ co i ∧ co i ≤ 1) → co p = 1 → ‖v‖ ≤ 1 → (inner ℝ v S.ν : ℝ) = m₀ →
      (∀ᵐ x ∂(μ.restrict (S.G ι)), ∀ (i j : J) (c : ℝ²), x ∈ S.G ι → i ≠ j → c ≠ 0 → Dens.FlatAt (μ.restrict (S.G ι)) x c → Dens.FillsHalf (E i) x (-c) →
        Dens.FillsHalf (E j) x c → (co i - co j) * (inner ℝ v c : ℝ) ≤ q) →
      (∀ (x : ℝ²) (i : J) (D : ℝ), RimPoint S ι μ (E i) x → Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → co i * m₀ ≤ D + err) →
      m₀ * S.lam ≤ q * μ.real Set.univ + (err + CC * (ι + η)) * S.lam)
    (hCC : CC * (ι + ηc) ≤ ε / 4) (hvol : volume.real (S.strip ι \ B.K.E B.p) ≤ ηc * ι * S.lam ^ 2) : (cStar - 5 / 8 * ε) * S.lam ≤ B.μ.real Set.univ := by
  classical
  have hcs := (cStar_bounds hu).1
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = cStar - ε / 4 := ⟨_, rfl⟩
  have hm : 0 ≤ m₀ := by linarith
  have hm1 : m₀ < 0.317 := by linarith
  have hν : ‖S.ν‖ = 1 := norm_e _
  have hιb0 : 0 < ιb := by rw [hιb]; positivity
  have hιb1 : ιb ≤ 1 / 100 := by rw [hιb]; linarith
  let co : B.K.ι → ℝ := fun j => if j = B.p then 1 else if S.Along (B.K.dir j) then 0 else 1 / 2
  have hco : ∀ j, (j = B.p ∧ co j = 1) ∨ (j ≠ B.p ∧ S.Along (B.K.dir j) ∧ co j = 0) ∨ (j ≠ B.p ∧ ¬ S.Along (B.K.dir j) ∧ co j = 1 / 2) := by
    intro j
    by_cases h1 : j = B.p
    · exact Or.inl ⟨h1, by simp only [co, if_pos h1]⟩
    · by_cases h2 : S.Along (B.K.dir j)
      · exact Or.inr (Or.inl ⟨h1, h2, by simp only [co, if_neg h1, if_pos h2]⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, by simp only [co, if_neg h1, if_neg h2]⟩)
  have h := hcal S ι ηc m₀ 1 (ε / 8) B.μ B.K.E B.p co (m₀ • S.ν) hι hι1 hηc hm le_rfl (by positivity) B.K.part B.K.iso hvol
    (fun j => by rcases hco j with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> norm_num) (by simp only [co, if_true])
    (by rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hm]; linarith) (by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring)
    (Eventually.of_forall fun x i j c hx hij hc hflat hi hj => ?_) fun x i D hx hD => ?_
  · have h1 : m₀ * S.lam ≤ B.μ.real Set.univ + (ε / 8 + ε / 4) * S.lam := by
      have := mul_le_mul_of_nonneg_right (add_le_add (le_refl (ε / 8)) hCC) S.lam_pos.le
      linarith
    have h2 : (cStar - 5 / 8 * ε) * S.lam = m₀ * S.lam - (ε / 8 + ε / 4) * S.lam := by rw [hm₀]; ring
    linarith
  · -- the boundaries
    have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
    have e1 : (inner ℝ (m₀ • S.ν) c : ℝ) = m₀ * inner ℝ c S.ν := by rw [real_inner_smul_left, real_inner_comm]
    have half : |co i - co j| ≤ 1 / 2 → (co i - co j) * (inner ℝ (m₀ • S.ν) c : ℝ) ≤ 1 := by
      intro h1
      have h2 := hpf B.lim B.K i j x c hx hij hc hflat hi hj
      have h3 : |(inner ℝ (m₀ • S.ν) c : ℝ)| ≤ m₀ * ‖c‖ := by
        refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hm]
      have h4 : (co i - co j) * (inner ℝ (m₀ • S.ν) c : ℝ) ≤ 1 / 2 * (m₀ * ‖c‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul h1 h3 (abs_nonneg _) (by norm_num)
      have h5 : m₀ * ‖c‖ ≤ 0.317 * ‖c‖ := mul_le_mul_of_nonneg_right hm1.le hc0
      linarith
    have hprice : ∀ {k : B.K.ι} {w : ℝ²}, S.Along (B.K.dir k) → k ≠ B.p → w ≠ 0 → Dens.FlatAt (B.μ.restrict (S.G ι)) x w → Dens.FillsHalf (B.K.E B.p) x (-w) →
        Dens.FillsHalf (B.K.E k) x w → m₀ * (inner ℝ w S.ν : ℝ) ≤ 1 := fun hk hkp hw f1 f2 f3 =>
      pair_price B hpf hB (by positivity) (by linarith) hϑ hη₂ hη hm (by linarith) (by linarith) (fun n => (htilt n).trans (by linarith)) hk hkp hx hw f1 f2 f3
    rcases hco i with ⟨i1, i2⟩ | ⟨i1, i3, i2⟩ | ⟨i1, i3, i2⟩ <;> rcases hco j with ⟨j1, j2⟩ | ⟨j1, j3, j2⟩ | ⟨j1, j3, j2⟩
    · exact absurd (i1.trans j1.symm) hij
    · rw [i2, j2, e1, sub_zero, one_mul]
      exact hprice j3 j1 hc hflat (i1 ▸ hi) hj
    · refine half ?_
      rw [i2, j2, abs_le]
      constructor <;> norm_num
    · rw [i2, j2, e1]
      have h1 := hprice (w := -c) i3 i1 (neg_ne_zero.2 hc) (Box.flatAt_neg hflat) (by rw [neg_neg]; exact j1 ▸ hj) hi
      rw [inner_neg_left] at h1
      linarith
    all_goals
      refine half ?_
      rw [i2, j2, abs_le]
      constructor <;> norm_num
  · -- the rim
    have hD0 : 0 ≤ D := ge_of_tendsto hD (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      positivity)
    rcases hco i with ⟨i1, i2⟩ | ⟨i1, i3, i2⟩ | ⟨i1, i3, i2⟩ <;> rw [i2]
    · subst i1
      have h1 := rim_at B (δ := ε / 100) hx hD hιb0 hιb1 hϑ hη₂ hη.le (by linarith) (by linarith) hxB hB (by positivity) (by linarith) htilt
      rw [one_mul]
      by_contra hcon
      rw [not_le] at hcon
      have h2 : D ≤ 1 := by linarith
      have h3 : 8 * ιb * D ≤ 8 * ιb * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (cStar - ε / 8) * (12 * ιb) ≤ 1 * (12 * ιb) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [hιb] at h1 h3 h4
      linarith
    · linarith
    · have h1 := hro S ι θ B i x D hι i3 hx hD
      linarith

set_option maxHeartbeats 2000000 in
/-- **Case (H).** -/
theorem blockRun30 (hu : CStarUpper) (hl : CStarFloor 0.2044) (hBP : BoxPrice 0.2044) (hpf : Box.PairFloor 0.2044) (hro : RimOther 0.2044) : BlockRun30 := by
  obtain ⟨σ₁, hσ₁, CE, hCE, hBE⟩ := blockExists_of hullLocal column
  obtain ⟨CC, hCC, hcal⟩ := calibration
  obtain ⟨c₁, hc₁, hBP⟩ := hBP
  have hcs := (cStar_bounds hu).1
  have hcl : 0.2044 ≤ cStar := hl
  intro ε₀ hε₀
  obtain ⟨ε, hε, hεε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 / 100 := ⟨min ε₀ (1 / 100), lt_min hε₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  -- the constants
  obtain ⟨ηc, hηc⟩ : ∃ ηc, ηc = ε / (8 * (CC + 1)) := ⟨_, rfl⟩
  have hηc0 : 0 < ηc := by rw [hηc]; positivity
  have hηcC : CC * ηc ≤ ε / 8 := by
    have h1 : (CC + 1) * ηc = ε / 8 := by
      rw [hηc]
      field_simp
    linarith
  obtain ⟨ιb, hιb⟩ : ∃ ιb, ιb = ε / 200 := ⟨_, rfl⟩
  have hιb0 : 0 < ιb := by rw [hιb]; positivity
  obtain ⟨η₀, hη₀, hBP⟩ := hBP (ιb / 2) (by positivity) (by rw [hιb]; linarith) (ε / 8) (by positivity) (by linarith)
  obtain ⟨NB, xB, hxB, hBP⟩ := hBP η₀ hη₀ le_rfl
  have hB : BoxBound (ιb / 2) (ιb / 2 * 0.2044 / 16) (c₁ * (ιb / 2) * η₀) η₀ (cStar - ε / 8) NB xB := hBP
  refine ⟨min (1 / 100) ηc, by positivity, fun ι hι hι1 => ?_⟩
  have hιa : ι ≤ 1 / 100 := hι1.trans (min_le_left _ _)
  have hιc : ι ≤ ηc := hι1.trans (min_le_right _ _)
  obtain ⟨ηE, hηE⟩ : ∃ ηE, ηE = min 1 (min (σ₁ / ι) (ηc / (CE + 1))) := ⟨_, rfl⟩
  have e0 : 0 < ηE := by rw [hηE]; positivity
  have e1 : ηE ≤ 1 := by rw [hηE]; exact min_le_left _ _
  have e2 : ι * ηE ≤ σ₁ := by
    have : ηE ≤ σ₁ / ι := by rw [hηE]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hι] at this
    linarith
  have e3 : CE * ηE ≤ ηc := by
    have : ηE ≤ ηc / (CE + 1) := by rw [hηE]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨ι * ηE, by positivity, xB / 4, by positivity, 1, one_pos, fun K Λ => ?_⟩
  -- a sequence of runs that are too cheap
  by_contra hcon
  push Not at hcon
  choose A H a N i θ p g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 using fun n : ℕ => hcon n
  have hs : ∀ n, 0 < √(H n).D := fun n => Real.sqrt_pos.2 (by linarith [(H n).D_ge])
  have hΛ : 0 < Λ := by
    have h1 : 0 < Λ * (N 0 : ℝ) := (hs 0).trans_le (g2 0)
    exact pos_of_mul_pos_left h1 (Nat.cast_nonneg _)
  obtain ⟨ψ, hψ, lam, ⟨l1, -⟩, φ, l2, l3⟩ := exists_sub (fun n => (N n : ℝ) / √(H n).D) (fun n => (H n).α (i n) + π) (lo := 1 / Λ) (hi := Λ) fun n => by
    constructor
    · rw [div_le_div_iff₀ hΛ (hs n)]
      linarith [g2 n]
    · rw [div_le_iff₀ (hs n)]
      exact g3 n
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) l1
  have htop : Tendsto (fun n => (H n).D) atTop atTop := tendsto_atTop_mono g1 tendsto_natCast_atTop_atTop
  let S : Runs :=
    { A := A ∘ ψ
      H := fun n => H (ψ n)
      a := a ∘ ψ
      N := N ∘ ψ
      i := i ∘ ψ
      φ := φ
      lam := lam
      K := K
      lam_pos := hlam
      top := htop.comp hψ.tendsto_atTop
      len := l2
      turn := fun n => g4 (ψ n)
      lo := fun n => g7 (ψ n)
      hi := fun n => g8 (ψ n)
      dir := l3 }
  have hcost : ∀ n, (H n).cost ι (a n) (N n) ≤ (cStar - ε) * N n := fun n =>
    (g10 n).le.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  obtain ⟨ψ', hψ', B, hvol⟩ := hBE S ι ηE Λ (θ ∘ ψ) (p ∘ ψ) hι hιa e0 e1 e2 (fun n => g6 (ψ n)) fun n => by
    change (H (ψ n)).cost ι (a (ψ n)) (N (ψ n)) ≤ Λ * √(H (ψ n)).D
    refine (hcost _).trans (le_trans ?_ (g3 (ψ n)))
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  have hvol' : CE * ηE * ι * S.lam ^ 2 ≤ ηc * ι * S.lam ^ 2 := by
    have := mul_le_mul_of_nonneg_right e3 (show 0 ≤ ι * S.lam ^ 2 by positivity)
    linarith
  have hlow := block_cost B hpf hro hu hε hε1 (by linarith) hιb (by positivity) (by positivity) hη₀ hxB hB (fun n => g9 (ψ (ψ' n))) hι hιa hηc0 hcal (by
    have := mul_le_mul_of_nonneg_left hιc hCC
    linarith) (hvol.trans hvol')
  -- the upper bound of the mass
  have hup : B.μ.real Set.univ ≤ (cStar - ε) * lam := by
    refine le_of_forall_pos_le_add fun t ht => B.mass _ ?_
    have h1 : Tendsto (fun n => (cStar - ε) * ((N (ψ (ψ' n)) : ℝ) / √(H (ψ (ψ' n))).D)) atTop (𝓝 ((cStar - ε) * lam)) := (l2.comp hψ'.tendsto_atTop).const_mul _
    filter_upwards [h1.eventually_lt_const (show (cStar - ε) * lam < (cStar - ε) * lam + t by linarith)] with n hn
    change (H (ψ (ψ' n))).cost ι (a (ψ (ψ' n))) (N (ψ (ψ' n))) ≤ ((cStar - ε) * lam + t) * √(H (ψ (ψ' n))).D
    refine (hcost _).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hn.le (hs (ψ (ψ' n))).le
    rwa [mul_assoc, div_mul_cancel₀ _ (hs (ψ (ψ' n))).ne'] at h2
  have h1 : (cStar - 5 / 8 * ε) * lam ≤ (cStar - ε) * lam := le_trans hlow hup
  have h2 := mul_pos hε hlam
  linarith

end

end RimThirty

end E99Hoop
