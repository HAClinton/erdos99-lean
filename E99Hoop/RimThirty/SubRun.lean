import E99Hoop.RimThirty.Short
import E99Hoop.Block.GeoFlat

/-!
# A short flat run round a rim point of the block (Lean push HG)

`sub_run`: in a sequence of runs at the scale `√D`, round the point `x e φ` of the limit rim there is for every small `ρ` and all large `n` a run of about `ρ √D` sides that is flat
(`Rim.Fr.Flat`), its chord centred at `o n + √D x e φ` up to `κ√D`, its frame within `κ` of `φ`.

Used: `Ge.near`, `Ge.turn_in`, `Ge.ev_N` (push HBLK), `Fr.exists_chord`, `Fr.Flat` (push HFLAT).
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of `GAINR:RIM`, case (H).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace RimThirty

open Rim Block

noncomputable section

set_option maxHeartbeats 1000000 in
theorem sub_run (S : Runs) {xp ρ κ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) (h1 : 2 * ρ ≤ xp) (h2 : 2 * ρ ≤ S.lam - xp) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 40)
    (hK : ρ * Ge.K₁ S ≤ δ ^ 2 / 2) : ∀ᶠ n in atTop, ∃ (a : ℤ) (N : ℕ) (β d : ℝ), Fr.Flat (S.H n) a N β d (δ ^ 2) ∧ ρ * S.R n - 1 ≤ N ∧ (N : ℝ) ≤ ρ * S.R n ∧
      dist (Fr.mid (S.H n) a β d) (S.o n + S.R n • (xp • e S.φ)) ≤ κ * S.R n ∧ dist (e (β - π)) (e S.φ) ≤ κ ∧ |S.β n - β| ≤ κ := by
  have hδ2 : δ ^ 2 ≤ 1 / 1600 := by nlinarith
  have hK0 := Ge.K₁_nonneg S
  filter_upwards [Ge.turn_in S, Ge.near S (M := S.lam + 1) (κ := κ / 4) (by linarith [S.lam_pos]) (by positivity), Ge.ev_N S (κ := ρ / 2) (by positivity),
    Ge.ev_R S (4 / ρ), Ge.ev_R S (4 / κ), Ge.ev_R S (4 * Ge.K₁ S / κ), Ge.ev_R S (8 / (ρ * κ)), Ge.ev_R S 108900] with n t1 t2 t3 b1 b2 b3 b4 b5
  have hR := Ge.R_pos S n
  have hD := Ge.R_sq S n
  rw [div_le_iff₀ hρ] at b1
  rw [div_le_iff₀ hκ] at b2 b3
  rw [div_le_iff₀ (by positivity)] at b4
  obtain ⟨n1, n2⟩ := abs_le.1 t3
  have hρR : 0 < ρ * S.R n := by positivity
  -- the number of sides and the first corner
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊ρ * S.R n⌋₊ := ⟨_, rfl⟩
  have N1 : (N : ℝ) ≤ ρ * S.R n := by rw [hN]; exact Nat.floor_le hρR.le
  have N2 : ρ * S.R n - 1 ≤ N := by
    have := Nat.lt_floor_add_one (ρ * S.R n)
    rw [← hN] at this
    linarith
  have N3 : (3 : ℝ) ≤ N := by linarith
  have N4 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊xp * S.R n + N / 2⌋ := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ xp * S.R n + N / 2 := by rw [hm]; exact Int.floor_le _
  have m2 : xp * S.R n + N / 2 < m + 1 := by rw [hm]; exact Int.lt_floor_add_one _
  have hx1 : 2 * ρ * S.R n ≤ xp * S.R n := mul_le_mul_of_nonneg_right h1 hR.le
  have hx2 : 2 * ρ * S.R n ≤ (S.lam - xp) * S.R n := mul_le_mul_of_nonneg_right h2 hR.le
  have m3 : (N : ℤ) ≤ m := by
    have : (N : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have m4 : m ≤ S.N n := by
    have : (m : ℝ) ≤ S.N n := by linarith
    exact_mod_cast this
  have m4' : (m : ℝ) ≤ S.N n := by exact_mod_cast m4
  have m3' : (N : ℝ) ≤ m := by exact_mod_cast m3
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = S.a n + S.N n - m := ⟨_, rfl⟩
  have ha' : (a : ℝ) = S.a n + S.N n - m := by rw [ha]; push_cast; ring
  -- the turning
  have hturn : (S.H n).turn a N ≤ Ge.K₁ S / S.R n := by
    have := t1 (a + N - 1) a (by omega) (by omega) (by omega) (by omega)
    exact (le_abs_self _).trans this
  have hN0 : (0 : ℝ) < N := by linarith
  have T1 : Ge.K₁ S / S.R n ≤ δ ^ 2 / (2 * N) := by
    rw [div_le_div_iff₀ hR (by positivity)]
    have k1 : Ge.K₁ S * N ≤ Ge.K₁ S * (ρ * S.R n) := mul_le_mul_of_nonneg_left N1 hK0
    have k2 := mul_le_mul_of_nonneg_right hK hR.le
    linarith
  have hsum : δ ^ 2 / (2 * N) + δ ^ 2 / (2 * N) = δ ^ 2 / N := by
    field_simp
    norm_num
  have T2 : δ ^ 2 / N ≤ δ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have T3 : δ ^ 2 / N ≤ κ / 4 := by
    rw [div_le_iff₀ hN0]
    have : κ * (ρ * S.R n - 1) ≤ κ * N := mul_le_mul_of_nonneg_left N2 hκ.le
    have k3 : κ * 1 ≤ κ * (ρ * S.R n / 4) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    nlinarith
  obtain ⟨β, d, hd, hc, hang, hlev⟩ := Fr.exists_chord (S.H n) (a := a) (N := N) N4 (δ := δ ^ 2 / (2 * N)) (T := δ ^ 2 / N) (by positivity) (by linarith) (by linarith)
  rw [mul_div_cancel₀ _ hN0.ne'] at hlev
  have hnear : 33 / 10 / √√(S.H n).D ≤ 1 / 100 := by
    have k1 : (330 : ℝ) ≤ √√(S.H n).D := Real.le_sqrt_of_sq_le (by change _ ≤ S.R n; linarith)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have F : Fr.Flat (S.H n) a N β d (δ ^ 2) :=
    { η0 := by positivity
      η1 := by linarith
      d0 := hd
      N1 := N4
      ND := by rw [← hD]; nlinarith
      chord := hc
      lev := hlev
      ang := fun j j1 j2 => (hang j j1 j2).trans (by nlinarith [sq_nonneg δ])
      near := hnear }
  -- the two ends of the run
  obtain ⟨u1, -, u2⟩ := t2 a (by
    rw [ha', show (S.a n + S.N n - m : ℝ) - (S.a n + S.N n) = -(m : ℝ) by ring, abs_neg, abs_of_nonneg (by linarith)]
    nlinarith)
  obtain ⟨-, -, v2⟩ := t2 (a + N) (by
    push_cast
    rw [ha', show (S.a n + S.N n - m + N : ℝ) - (S.a n + S.N n) = -((m : ℝ) - N) by ring, abs_neg, abs_of_nonneg (by linarith)]
    nlinarith)
  refine ⟨a, N, β, d, F, N2, N1, ?_, ?_, ?_⟩
  · have hmid : Fr.mid (S.H n) a β d = (S.H n).c a + (1 / 2 : ℝ) • ((S.H n).c (a + N) - (S.H n).c a) := by
      rw [hc, Fr.mid, smul_smul]
      congr 2
      ring
    have e1 : Fr.mid (S.H n) a β d - (S.o n + S.R n • (xp • e S.φ)) =
        ((1 / 2 : ℝ) • ((S.H n).c a - S.o n - ((S.a n + S.N n : ℝ) - a) • e S.φ) +
          (1 / 2 : ℝ) • ((S.H n).c (a + N) - S.o n - ((S.a n + S.N n : ℝ) - ((a + N : ℤ) : ℝ)) • e S.φ)) + ((m : ℝ) - N / 2 - xp * S.R n) • e S.φ := by
      rw [hmid]
      push_cast
      rw [ha']
      module
    rw [dist_eq_norm, e1]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_add_le ((1 / 2 : ℝ) • ((S.H n).c a - S.o n - ((S.a n + S.N n : ℝ) - a) • e S.φ))
      ((1 / 2 : ℝ) • ((S.H n).c (a + N) - S.o n - ((S.a n + S.N n : ℝ) - ((a + N : ℤ) : ℝ)) • e S.φ))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at k1
    have k2 : ‖((m : ℝ) - N / 2 - xp * S.R n) • e S.φ‖ ≤ 1 := by
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith
  · have k1 : e (β - π) - e S.φ = (e ((S.H n).α a) - e β) - (e ((S.H n).α a) + e S.φ) := by
      have := e_add_pi (β - π)
      rw [sub_add_cancel] at this
      rw [this]
      abel
    rw [dist_eq_norm, k1]
    refine (norm_sub_le _ _).trans ?_
    have k2 : ‖e ((S.H n).α a) - e β‖ ≤ δ ^ 2 / N := (dist_e_le _ _).trans (hang a le_rfl (by omega))
    linarith
  · have k1 := t1 (S.i n) a (S.lo n) (S.hi n) (by omega) (by omega)
    have k2 := hang a le_rfl (by omega)
    have k3 : Ge.K₁ S / S.R n ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      linarith
    change |(S.H n).α (S.i n) - β| ≤ κ
    calc |(S.H n).α (S.i n) - β| ≤ |(S.H n).α (S.i n) - (S.H n).α a| + |(S.H n).α a - β| := abs_sub_le _ _ _
      _ ≤ κ := by linarith

end

end RimThirty

end E99Hoop
