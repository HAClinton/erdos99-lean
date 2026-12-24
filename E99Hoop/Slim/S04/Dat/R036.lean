import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S02.K_R_m7_384
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B2D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R036: 4 levels of table R, layout m7_384. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R036_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ ((R036.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.panOK Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ ((R036.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.panOK Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ ((R036.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.panOK Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ ((R036.getD 3 []).map PanE.p) = true := by decide +kernel
theorem turns : ∀ lev ∈ R036, ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n := by decide +kernel
theorem errs : errsB kR15N24 R036.flatten = true := by decide +kernel

theorem all : ∀ lev ∈ R036, Slim.S02.Lev.panOK Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

end R036_

theorem R036_ok : ChunkOK W15b198.tableR kR15N24 R036 := (ChunkG.of Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) rfl R036_.all R036_.turns R036_.errs).toOK

end E99Hoop.Slim.S04.Dat
