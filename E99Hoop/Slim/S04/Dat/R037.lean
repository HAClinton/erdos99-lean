import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S02.K_R_m7_192
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B2D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R037: 2 levels of table R, layout m7_192. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R037_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ ((R037.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.panOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ ((R037.getD 1 []).map PanE.p) = true := by decide +kernel
theorem turns : ∀ lev ∈ R037, ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_192.l.P.n := by decide +kernel
theorem errs : errsB kR15N24 R037.flatten = true := by decide +kernel

theorem all : ∀ lev ∈ R037, Slim.S02.Lev.panOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩

end R037_

theorem R037_ok : ChunkOK W15b198.tableR kR15N24 R037 := (ChunkG.of Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl R037_.all R037_.turns R037_.errs).toOK

end E99Hoop.Slim.S04.Dat
