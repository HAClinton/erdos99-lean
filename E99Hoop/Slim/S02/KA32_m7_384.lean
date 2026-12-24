import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S02.KSmall32
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
namespace E99Hoop.Slim.S02.KA32_m7_384
open PairCert S04 S05 Kn
noncomputable section
def l : Lay := layM 5
noncomputable def lit : {y : Nat // encK l K32 wA W15b198.tableA = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
def glob : Glob := decK l wA lit.1
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
theorem tab_ok : Lev.TabL (groupsC s32 W15b198.tableA) l.P glob circ (29 / 100) := tabL32_A (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KA32_m7_384
