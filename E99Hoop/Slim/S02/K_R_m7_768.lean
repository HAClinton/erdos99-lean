import E99Hoop.Slim.S02.KFast
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
namespace E99Hoop.Slim.S02.KR_m7_768
open PairCert S04 S05 Kn
noncomputable section
def l : Lay := layM 6
noncomputable def lit : {y : Nat // encK l K24 wR W15b198.tableR = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
def glob : Glob := decK l wR lit.1
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableR) l.P glob circ (29 / 100) := tabL_R (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KR_m7_768
