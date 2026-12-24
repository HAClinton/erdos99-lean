import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_R_m7_768
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B7D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R086: 1 levels of table R, layout m7_768,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R086_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R086.getD 0 []).map PanE.p) = true := by decide +kernel
theorem h0 : HoldL s24 24 W15b198.tableR ((R086.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k0

end R086_

open R086_ in
theorem R086_holds : ∀ lev ∈ R086, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, fun _ h => absurd h List.not_mem_nil⟩

end E99Hoop.Slim.S04.Dat
