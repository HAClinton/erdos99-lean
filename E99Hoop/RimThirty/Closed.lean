import E99Hoop.RimThirty.Main
import E99Hoop.ShortRun.Main

/-!
# Theorem G from the wave certificate alone (Lean push HG)

* `rimPrice30_of_boxPrice : BoxPrice 0.2044 → ExistsWave 0.2044 → RimPrice30`: the goal of the brief, word for word.
* **`rimPrice30 : ExistsWave 0.2044 → RimPrice30`**, with push HBOX's `Box.boxPrice`.

Case (T) is push HRIM's `ShortRun.longStep`.

Rows proposed (the registry holds the reviewed verdict): `GAINR:RIM`.
-/

namespace E99Hoop

namespace RimThirty

/-- **Theorem G** from Proposition B and the wave certificate. -/
theorem rimPrice30_of_boxPrice (hBP : BoxPrice 0.2044) (hw : ExistsWave 0.2044) : RimPrice30 :=
  rimPrice30_of_box hBP hw (ShortRun.longStep (by norm_num) hw)

/-- **Theorem G**: near tilt 30° the rim costs at least `c_* - ε`, from the wave certificate. -/
theorem rimPrice30 (hw : ExistsWave 0.2044) : RimPrice30 := rimPrice30_of_long hw (ShortRun.longStep (by norm_num) hw)

end RimThirty

end E99Hoop
