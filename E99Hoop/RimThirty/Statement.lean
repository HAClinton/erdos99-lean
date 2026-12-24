import E99Hoop.ShortRun.Statement
import E99Hoop.Interfaces.Walls

/-!
# Theorem G (section 9.9 of the text): the rim near tilt 30°, the parts as statements (Lean push HG)

`RimPrice30` goes by induction on the length of a run, as push HRIM does for Theorem 6.1 (`ShortRun/Statement.lean`): runs of at most `s₀ √D` sides (`ShortRun30`, case (F) of the
text), runs between `√D/Λ` and `Λ √D` (`BlockRun30`, case (H)), and longer ones (`ShortRun.LongStep`, case (T), one lemma for Theorem 6.1 and Theorem G). The first run and the sides in
sharply turning runs are HRIM's `FirstRun` and `SharpFew`.

Differences from the text: `ι` is small against `ε` (the text has `ι = 1/100`), which Proposition B allows; and the sides in sharply turning runs are exceptional, as in 6.7, because C7
isn't in Lean. `σ` is the accuracy of the lattice in the strip, a constant that comes after `ι`.

Rows proposed (the registry holds the reviewed verdict): none of its own; `GAINR:RIM`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace RimThirty

open Rim

noncomputable section

/-- **Case (F).** A clean run of at most `s₀ √D` sides that turns by at most `K/D` a side, near tilt 30° to a lattice that fits its strip, costs at least `c_* - ε` a side. -/
def ShortRun30 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ι₁ : ℝ, 0 < ι₁ ∧ ∀ ι : ℝ, 0 < ι → ι ≤ ι₁ → ∃ σ : ℝ, 0 < σ ∧ ∃ r : ℝ, 0 < r ∧ ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ N₀ : ℝ, ∀ K : ℝ, ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ : ℝ) (p : ℝ²), N₀ ≤ N → (N : ℝ) ≤ s₀ * √H.D →
      H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι σ a N θ p → a ≤ i → i < a + N → tiltDist (H.α i - θ) (π / 6) ≤ r →
      (cStar - ε) * N ≤ H.cost ι a N

/-- **Case (H).** The same for runs of between `√D/Λ` and `Λ √D` sides, `D` large. -/
def BlockRun30 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ι₁ : ℝ, 0 < ι₁ ∧ ∀ ι : ℝ, 0 < ι → ι ≤ ι₁ → ∃ σ : ℝ, 0 < σ ∧ ∃ r : ℝ, 0 < r ∧ ∃ ϑ : ℝ, 0 < ϑ ∧
    ∀ K Λ : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ : ℝ) (p : ℝ²), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι σ a N θ p → a ≤ i → i < a + N →
      tiltDist (H.α i - θ) (π / 6) ≤ r → (cStar - ε) * N ≤ H.cost ι a N

end

end RimThirty

end E99Hoop
