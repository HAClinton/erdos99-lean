import E99Hoop.RimThirty.Frame
import E99Hoop.Rim.ShortRun

/-!
# A good box over a flat run (Lean push HG)

`cost_ge`: rows are laid over a flat run; over the chord stands a box of height `3.8 ιN`, from the depth `1.9 ιN` to the height `1.9 ιN`, and its collars have height `ιℓ/2`. The upper
collar lies in the rows, the lower one at the depths `1.4 ιN` to `1.9 ιN`, inside the strip where the lattice of the run fits. So the box is good, and a price for good boxes is
a price for the run.

Difference from the text (section 9.9, the paragraph on a box on the rim): there the box has the least height `4ιℓ` and collars of height `ιℓ`, and a part of the lower collar sticks out of the strip,
which has to be counted. With `κ = ι/2` nothing sticks out. And the box ends `6ιN + 50` before the ends of the chord, so no sides beyond the run are needed; this loses a share
`12ι` of the length, which is why `ι` is small against `ε` here.

Used: `Rim/FlatGeom.lean` (push HFLAT), `Cut/Rows4.lean` (push HCUT).
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of `GAINR:RIM`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace RimThirty

open Rim

noncomputable section

variable {A : Finset ℝ²} {H : RimData A}

/-- What Proposition B gives, for fixed constants. -/
def BoxBound (κ ϑ η₂ η c L xB : ℝ) : Prop :=
  ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (β ℓ H x : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → 1 ≤ ℓ → L ≤ ℓ → |x| ≤ xB →
    GoodBox κ ϑ η₂ η x Y 𝒯 a β ℓ H → c * ℓ < exIn 𝒯 (boxPart a β ℓ 0 H)

/-- The box in the coordinates of the frame. -/
theorem mem_box {z₀ : ℝ²} {φ x₀ y₀ ℓ y₁ y₂ : ℝ} {z : ℝ²} : z ∈ boxPart (Price.pt z₀ φ x₀ y₀) φ ℓ y₁ y₂ ↔
    (x₀ ≤ pos z₀ φ z ∧ pos z₀ φ z < x₀ + ℓ) ∧ y₀ + y₁ ≤ lvl z₀ φ z ∧ lvl z₀ φ z < y₀ + y₂ := by
  have h1 : inner ℝ (z - Price.pt z₀ φ x₀ y₀) (e φ) = pos z₀ φ z - x₀ := by
    rw [show z - Price.pt z₀ φ x₀ y₀ = (z - z₀) - (Price.pt z₀ φ x₀ y₀ - z₀) by abel, inner_sub_left]
    change pos z₀ φ z - pos z₀ φ _ = _
    rw [Price.pos_pt]
  have h2 : inner ℝ (z - Price.pt z₀ φ x₀ y₀) (e (φ + π / 2)) = lvl z₀ φ z - y₀ := by
    rw [show z - Price.pt z₀ φ x₀ y₀ = (z - z₀) - (Price.pt z₀ φ x₀ y₀ - z₀) by abel, inner_sub_left]
    change lvl z₀ φ z - lvl z₀ φ _ = _
    rw [Price.lvl_pt]
  unfold boxPart
  rw [Set.mem_ofPred_eq, h1, h2]
  constructor
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h3, h4⟩, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1600000 in
/-- **The price of a flat run from the price of good boxes**, in the form of a window: `h = 1.9 ιN`, the box of length `ℓ` stands over the chord from the level `-h` to the level
`h`, and only its lower collar enters: it is clean up to `ϑℓ`, and one lattice fits there, at a tilt of `30° + x` against the chord. -/
theorem box_ge {a : ℤ} {N : ℕ} {β d δ ι ϑ η₂ η c L xB θ x ℓ h : ℝ} {p a₀ : ℝ²} (F : Fr.Flat H a N β d (δ ^ 2)) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 40) (hι : 0 < ι)
    (hι1 : ι ≤ 1 / 100) (hN : 200 ≤ ι * N) (hND : (N : ℝ) ≤ √H.D / 100) (hη : 0 ≤ η) (hη₂ : 0 ≤ η₂)
    (hB : BoxBound (ι / 2) ϑ η₂ η c L xB) (hL : 2 * L ≤ N) (hϑ0 : 0 ≤ ϑ) (hℓ : ℓ = d - 12 * (ι * N) - 100) (hh : h = 19 / 10 * (ι * N))
    (ha₀ : a₀ = Price.pt (Fr.mid H a β d) (β - π) (-(ℓ / 2)) (-h)) (hcl : exIn H.tri (boxPart a₀ (β - π) ℓ 0 (ι / 2 * ℓ)) ≤ ϑ * ℓ)
    (hfit : Fits (unitLattice θ p) A (boxPart a₀ (β - π) ℓ 0 (ι / 2 * ℓ)) η₂ (η₂ * (ι / 2) ^ 2 * ℓ ^ 2)) (hx : |x| ≤ xB)
    (hθ : tiltDist θ (β - π + π / 6 + x) = 0) : c * ℓ - 2 * δ * N ≤ exIn H.tri (boxPart a₀ (β - π) ℓ 0 (2 * h)) := by
  classical
  have hpi := Real.pi_pos
  have hN1 : 1 ≤ N := F.N1
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hδ2 : δ ^ 2 ≤ 1 / 1000 := by nlinarith
  have h3 : √3 / 2 ≤ 1 := by
    have : √3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have h30 : 4 / 5 ≤ √3 / 2 := by
    have : 8 / 5 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  obtain ⟨hd1, hd2⟩ := F.d_bounds
  have hd3 : 99 / 100 * N ≤ d := by
    have : (δ ^ 2) ^ 2 ≤ 1 / 1000 := by nlinarith [sq_nonneg δ]
    nlinarith
  set u := ι * N with hu
  have huN : u ≤ N / 100 := by nlinarith
  have hℓ1 : (N : ℝ) / 2 ≤ ℓ := by linarith
  have hℓ2 : ℓ ≤ N := by linarith
  set φ := β - π with hφ
  set z₀ := Fr.mid H a β d with hz₀
  -- the frame of the rows
  have hφ' : β - 2 * π + π = φ := by rw [hφ]; ring
  have heβ : e (β - 2 * π) = e β := by
    have := e_add_two_pi (β - 2 * π)
    rwa [sub_add_cancel, eq_comm] at this
  have hposN : ∀ z, pos (H.c (a + N)) φ z = pos z₀ φ z + d / 2 := fun z => by
    have h1 := Fr.pos_sub_pos z₀ β z (H.c (a + N))
    have h2 := Fr.pos_sub_pos (H.c (a + N)) β z (H.c (a + N))
    have h4 : pos (H.c (a + N)) (β - π) (H.c (a + N)) = 0 := by simp [pos]
    have h5 := F.pos_b
    linarith
  have hlvlN : ∀ z, lvl (H.c (a + N)) φ z = lvl z₀ φ z := fun z => by
    have h1 := Fr.lvl_sub_lvl z₀ β z (H.c (a + N))
    have h2 := Fr.lvl_sub_lvl (H.c (a + N)) β z (H.c (a + N))
    have h4 : lvl (H.c (a + N)) (β - π) (H.c (a + N)) = 0 := by simp [lvl]
    have h5 := F.lvl_b
    linarith
  -- the rows
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (h + 12))
  have hJ1 : 1 ≤ J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  have hcross : ∀ j ≤ N, |cross (e (β - 2 * π)) (H.c (a + (j : ℕ)) - H.c (a + (0 : ℕ)))| ≤ δ ^ 2 := fun j hj => by
    rw [heβ, Nat.cast_zero, add_zero]
    exact F.lev _ (by omega) (by omega)
  have hchord : H.c (a + (N : ℕ)) - H.c (a + (0 : ℕ)) = d • e (β - 2 * π) := by
    rw [heβ, Nat.cast_zero, add_zero]
    exact F.chord
  obtain ⟨𝒯', hrow⟩ := rows_of_adm H (J := J) (isRun H a N) hN1 hJ1 F.d0 hchord hcross hδ0 (by linarith)
  have hbox : Rows.Flat.Box A (H.c (a + N)) φ N (h + 12) := by
    have hD := H.D_ge
    obtain ⟨q1, q2⟩ := sqrt_facts hD
    obtain ⟨o1, o2, -⟩ := F.centre
    change |pos z₀ φ H.o| ≤ _ at o1
    change lvl z₀ φ H.o ≤ _ at o2
    -- the point of the hull under the middle of the chord, at the level of the centre
    set q := Price.pt z₀ φ 0 (lvl z₀ φ H.o) with hq
    have hqA : q ∈ hull A := by
      refine H.round.inside ?_
      rw [Metric.mem_closedBall]
      refine (Price.dist_le_pos_lvl z₀ φ _ _).trans ?_
      rw [hq, Price.pos_pt, Price.lvl_pt, sub_self, abs_zero, add_zero, zero_sub, abs_neg]
      change _ ≤ H.D / 2 - 11 / 10 * √H.D
      nlinarith
    have h1 := Rows.box_of_run (A := A) (v := fun j : ℕ => H.c (a + j)) (N := N) (β := β - 2 * π) (d := d) (δ := δ) (D := h + 12) (c := q) H.hoop.sep
      H.hoop.interior_nonempty (isRun H a N) hN1 F.d0 hchord hcross hδ0 (by linarith) hqA
      (by
        rw [hφ', hposN, hq, Price.pos_pt]
        linarith [F.d0])
      (by
        rw [hφ', hposN, hq, Price.pos_pt]
        linarith)
      (by
        rw [hφ', hlvlN, hq, Price.lvl_pt]
        have h4 : (N : ℝ) * N ≤ √H.D / 100 * (√H.D / 100) := mul_le_mul hND hND (by linarith) (by positivity)
        have h5 : h + 12 ≤ N := by linarith
        have h6 : 2 * (h + 12) * N ≤ 2 * (N * N) := by nlinarith
        nlinarith)
    rwa [hφ'] at h1
  rw [hφ'] at hrow
  set Y := Rows.laid A (H.c (a + N)) φ δ N J with hY
  -- the box
  have hin : ∀ z y₁ y₂, z ∈ boxPart a₀ φ ℓ y₁ y₂ → |pos z₀ φ z| ≤ ℓ / 2 ∧ -h + y₁ ≤ lvl z₀ φ z ∧ lvl z₀ φ z < -h + y₂ := fun z y₁ y₂ hz => by
    rw [ha₀] at hz
    obtain ⟨⟨h1, h2⟩, h4, h5⟩ := mem_box.1 hz
    exact ⟨abs_le.2 ⟨h1, by linarith⟩, h4, h5⟩
  have hG : (0 : ℝ) ≤ 2 * u := by linarith
  -- the lower collar
  have hlow : ∀ z ∈ boxPart a₀ φ ℓ 0 (ι / 2 * ℓ), z ∈ hull A := fun z hz => by
    obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
    have h5 : ι / 2 * ℓ ≤ u / 2 := by
      rw [hu]
      nlinarith
    have h6 : |pos z₀ φ z| ≤ d / 2 - 3 * (2 * u) := by linarith
    exact F.mem_hull hG (z := z) (by change _ ≤ lvl z₀ φ z; linarith) (by change lvl z₀ φ z ≤ _; linarith) (h6.trans (by linarith))
  have hgood : GoodBox (ι / 2) ϑ η₂ η x Y 𝒯' a₀ φ ℓ (2 * h) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : ι * ℓ ≤ u := mul_le_mul_of_nonneg_left hℓ2 hι.le
      linarith
    · linarith
    · -- (G1)
      refine (hrow.clean (h + 12) hbox).hp_mono fun z hz => ?_
      have hne : (boxPart a₀ φ ℓ 0 (2 * h)).Nonempty := ⟨Price.pt z₀ φ 0 0, by
        rw [ha₀, mem_box, Price.pos_pt, Price.lvl_pt]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
      obtain ⟨w, hw, hzw⟩ := (Metric.infDist_lt_iff hne).1 (lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by norm_num) hz : Metric.infDist z _ ≤ 10)
        (show (10 : ℝ) < 41 / 4 by norm_num))
      obtain ⟨h1, h2, h4⟩ := hin w _ _ hw
      have h5 := abs_le.1 ((Price.abs_pos_sub_le z₀ φ z w).trans hzw.le)
      have h6 := abs_le.1 ((Price.abs_lvl_sub_le z₀ φ z w).trans hzw.le)
      have h7 := abs_le.1 h1
      have h8 : (J : ℝ) * (4 / 5) ≤ J * (√3 / 2) := mul_le_mul_of_nonneg_left h30 (Nat.cast_nonneg _)
      change _ ∧ _ ∧ _ ∧ _
      rw [hposN, hlvlN]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
    · -- (G2), top
      rw [hrow.exTop _ fun z hz => ?_]
      · exact mul_nonneg hϑ0 (by linarith)
      · obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
        have h5 : ι / 2 * ℓ ≤ u / 2 := by
          rw [hu]
          nlinarith
        have h7 := abs_le.1 h1
        have h8 : (J : ℝ) * (4 / 5) ≤ J * (√3 / 2) := mul_le_mul_of_nonneg_left h30 (Nat.cast_nonneg _)
        rw [hposN, hlvlN]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h7.1, h7.2]
    · -- (G2), bottom
      rw [hrow.exIn_low hlow]
      exact hcl
    · -- (G3), top
      refine ⟨φ, _, ?_, (hrow.fit (boxPart a₀ φ ℓ (2 * h - ι / 2 * ℓ) (2 * h)) fun z hz => ?_).mono subset_rfl hη₂ (by positivity)⟩
      · rw [tiltDist_self]
        exact div_nonneg (by linarith) (by linarith)
      · obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
        have h5 : ι / 2 * ℓ ≤ u / 2 := by
          rw [hu]
          nlinarith
        have h7 := abs_le.1 h1
        have h8 : (J : ℝ) * (4 / 5) ≤ J * (√3 / 2) := mul_le_mul_of_nonneg_left h30 (Nat.cast_nonneg _)
        rw [hposN, hlvlN]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h7.1, h7.2]
    · -- (G3), bottom
      refine ⟨θ, p, ?_, hrow.fit_low (fun z hz => ?_) hfit⟩
      · rw [hθ]
        exact div_nonneg (by linarith) (by linarith)
      · obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
        have h5 : ι / 2 * ℓ ≤ u / 2 := by
          rw [hu]
          nlinarith
        rw [hlvlN]
        linarith
  have hprice := hB Y 𝒯' a₀ φ ℓ (2 * h) x hrow.sep hrow.del (by linarith) (by linarith) hx hgood
  -- back to the triangles of `A`
  have hex := hrow.excess (h + 12) (by linarith) hbox (boxPart a₀ φ ℓ 0 (2 * h)) fun z hz => by
    obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
    have h7 := abs_le.1 h1
    have h8 : (J : ℝ) * (4 / 5) ≤ J * (√3 / 2) := mul_le_mul_of_nonneg_left h30 (Nat.cast_nonneg _)
    rw [hposN, hlvlN]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h7.1, h7.2]
  linarith

/-- **The price of a flat run from the price of good boxes.** -/
theorem cost_ge {a : ℤ} {N : ℕ} {β d δ ι ϑ η₂ η c L xB ϑ' σ θ x : ℝ} {p : ℝ²} (F : Fr.Flat H a N β d (δ ^ 2)) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 40) (hι : 0 < ι)
    (hι1 : ι ≤ 1 / 100) (hN : 200 ≤ ι * N) (hND : (N : ℝ) ≤ √H.D / 100) (hη : 0 ≤ η) (hη₂ : 0 ≤ η₂)
    (hB : BoxBound (ι / 2) ϑ η₂ η c L xB) (hL : 2 * L ≤ N) (hcl : H.Clean ι ϑ' a N) (hϑ : 2 * ϑ' ≤ ϑ) (hϑ0 : 0 ≤ ϑ)
    (hfit : H.FitsStrip ι σ a N θ p) (hσ1 : σ ≤ η₂) (hσ2 : 16 * σ ≤ η₂) (hx : |x| ≤ xB) (hθ : tiltDist θ (β - π + π / 6 + x) = 0) :
    c * (d - 12 * (ι * N) - 100) - 2 * δ * N ≤ H.cost ι a N := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast F.N1
  have hδ2 : δ ^ 2 ≤ 1 / 1000 := by nlinarith
  obtain ⟨hd1, hd2⟩ := F.d_bounds
  have hd3 : 99 / 100 * N ≤ d := by
    have : (δ ^ 2) ^ 2 ≤ 1 / 1000 := by nlinarith [sq_nonneg δ]
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = ι * N := ⟨_, rfl⟩
  have huN : u ≤ N / 100 := by nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = d - 12 * (ι * N) - 100 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 19 / 10 * (ι * N) := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Price.pt (Fr.mid H a β d) (β - π) (-(ℓ / 2)) (-h) := ⟨_, rfl⟩
  have hℓ' := hℓ
  have hh' := hh
  rw [← hu] at hℓ' hh' hN
  have hℓ1 : (N : ℝ) / 2 ≤ ℓ := by linarith
  have hℓ2 : ℓ ≤ N := by linarith
  set φ := β - π with hφ
  set z₀ := Fr.mid H a β d with hz₀
  have hin : ∀ z y₁ y₂, z ∈ boxPart a₀ φ ℓ y₁ y₂ → |pos z₀ φ z| ≤ ℓ / 2 ∧ -h + y₁ ≤ lvl z₀ φ z ∧ lvl z₀ φ z < -h + y₂ := fun z y₁ y₂ hz => by
    rw [ha₀] at hz
    obtain ⟨⟨h1, h2⟩, h4, h5⟩ := mem_box.1 hz
    exact ⟨abs_le.2 ⟨h1, by linarith⟩, h4, h5⟩
  have hG : (0 : ℝ) ≤ 2 * u := by linarith
  -- the lower collar
  have hlow : ∀ z ∈ boxPart a₀ φ ℓ 0 (ι / 2 * ℓ), z ∈ hull A ∧ z ∈ H.band a N (ι * N) (2 * ι * N) ∧ z ∈ H.ends a N := fun z hz => by
    obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
    have h5 : ι / 2 * ℓ ≤ u / 2 := by
      rw [hu]
      nlinarith
    have h6 : |pos z₀ φ z| ≤ d / 2 - 3 * (2 * u) := by linarith
    have h7 := F.mem_hull hG (z := z) (by change _ ≤ lvl z₀ φ z; linarith) (by change lvl z₀ φ z ≤ _; linarith) (h6.trans (by linarith))
    have h8 := F.depth_le h7 (h6.trans (by linarith))
    have h9 := F.le_depth hG (z := z) (by change _ ≤ lvl z₀ φ z; linarith) h6
    change depth A z ≤ δ ^ 2 - lvl z₀ φ z at h8
    change -lvl z₀ φ z ≤ depth A z at h9
    have hsec := F.sector hG (z := z) (by change _ ≤ lvl z₀ φ z; linarith) (by change lvl z₀ φ z ≤ _; linarith [sq_nonneg δ]) (h1.trans (by linarith))
    have hend := F.ends hG (z := z) (by change _ ≤ lvl z₀ φ z; linarith) (by change lvl z₀ φ z ≤ _; linarith [sq_nonneg δ]) (h1.trans (by linarith))
    refine ⟨h7, ⟨h7, hsec, ?_, ?_⟩, hend⟩
    · rw [← hu]
      linarith
    · rw [show 2 * ι * N = 2 * u by rw [hu]; ring]
      linarith
  rw [← hℓ]
  refine (box_ge (p := p) F hδ0 hδ hι hι1 (by rwa [hu] at hN) hND hη hη₂ hB hL hϑ0 hℓ hh ha₀ ?_ ?_ hx hθ).trans ?_
  · have h1 : exIn H.tri (boxPart a₀ φ ℓ 0 (ι / 2 * ℓ)) ≤ exIn H.tri (H.band a N (ι * N / 2) (3 * ι * N)) := by
      refine exIn_mono' H.del H.adm fun z _ hz => ?_
      obtain ⟨-, ⟨k1, k2, k3, k4⟩, -⟩ := hlow z hz
      refine ⟨k1, k2, ?_, ?_⟩
      · linarith
      · nlinarith
    have h2 : exIn H.tri (H.band a N (ι * N / 2) (3 * ι * N)) ≤ ϑ' * N := hcl
    change exIn H.tri (boxPart a₀ φ ℓ 0 (ι / 2 * ℓ)) ≤ _
    nlinarith
  · refine Fits.mono hfit (fun z hz => ⟨(hlow z hz).2.1, (hlow z hz).2.2⟩) hσ1 ?_
    have h1 : (N : ℝ) ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
    have h2 : σ * ι ^ 2 * (N : ℝ) ^ 2 ≤ η₂ / 16 * ι ^ 2 * (4 * ℓ ^ 2) := by
      have h4 : σ * ι ^ 2 ≤ η₂ / 16 * ι ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact mul_le_mul h4 h1 (sq_nonneg _) (by positivity)
    refine h2.trans (le_of_eq ?_)
    ring
  · refine exIn_mono' H.del H.adm fun z hzA hz => ?_
    obtain ⟨h1, h2, h4⟩ := hin z _ _ hz
    have h5 := F.lvl_le hzA (h1.trans (by linarith))
    have h6 := F.depth_le hzA (h1.trans (by linarith))
    change depth A z ≤ δ ^ 2 - lvl z₀ φ z at h6
    refine ⟨hzA, F.sector hG (by change _ ≤ lvl z₀ φ z; linarith) h5 (h1.trans (by linarith)), depth_nonneg z, ?_⟩
    rw [show 3 * ι * N = 3 * u by rw [hu]; ring]
    linarith

end

end RimThirty

end E99Hoop
