import E99Hoop.RimThirty.Assembly
import E99Hoop.RimThirty.Short
import E99Hoop.RimThirty.BlockRun
import E99Hoop.Block.RimOther
import E99Hoop.Box.Closed
import E99Hoop.Rim.RunLattice
import E99Hoop.ShortRun.FewSides
import E99Hoop.ShortRun.FirstRun
import E99Hoop.Wall.Main

/-!
# Theorem G (Lean push HG)

* **`rimPrice30_of_box : BoxPrice 0.2044 → ExistsWave 0.2044 → LongStep 0.2044 → RimPrice30`**: the form of the brief, Theorem G from Proposition B, the wave certificate and case (T).
* **`rimPrice30_of_long : ExistsWave 0.2044 → LongStep 0.2044 → RimPrice30`**: the same with push HBOX's `Box.boxPrice`.

`ShortRun.LongStep` (runs that are long against `√D`; the one lemma that Theorem 6.1 and Theorem G share) is push HRIM's.

Rows proposed (the registry holds the reviewed verdict): `GAINR:RIM`.
-/

namespace E99Hoop

namespace RimThirty

/-- **Theorem G** from Proposition B, the wave certificate and case (T). -/
theorem rimPrice30_of_box (hBP : BoxPrice 0.2044) (hw : ExistsWave 0.2044) (hT : ShortRun.LongStep 0.2044) : RimPrice30 := by
  have hu : CStarUpper := cStarUpper_holds
  have hl : CStarFloor 0.2044 := cStarFloor_of_wave hw
  have h0 : 0 ≤ cStar := le_trans (by norm_num) hl
  exact rimPrice30_of hu hl Rim.runLattice ShortRun.firstRun ShortRun.sharpFew hT (shortRun30 (by norm_num) hu h0 hBP)
    (blockRun30 hu hl hBP (Box.pairFloor (by norm_num) hw) (Block.rimOther hw))

/-- **Theorem G** from the wave certificate and case (T). -/
theorem rimPrice30_of_long (hw : ExistsWave 0.2044) (hT : ShortRun.LongStep 0.2044) : RimPrice30 := rimPrice30_of_box (Box.boxPrice hw) hw hT

end RimThirty

end E99Hoop
