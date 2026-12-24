import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_R_m7_192
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B8D
import E99Hoop.Slim.S04.Dat.R087p1
import E99Hoop.Slim.S04.Dat.R087p2
import E99Hoop.Slim.S04.Dat.R087p3

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R087: 15 levels of table R, layout m7_192,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R087_

theorem errs : errsB kR15N24 R087.flatten = true := by decide +kernel

theorem h0 : HoldL s24 24 W15b198.tableR ((R087.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k0
theorem h1 : HoldL s24 24 W15b198.tableR ((R087.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k1
theorem h2 : HoldL s24 24 W15b198.tableR ((R087.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k2
theorem h3 : HoldL s24 24 W15b198.tableR ((R087.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k3
theorem h4 : HoldL s24 24 W15b198.tableR ((R087.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k4
theorem h5 : HoldL s24 24 W15b198.tableR ((R087.getD 5 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k5
theorem h6 : HoldL s24 24 W15b198.tableR ((R087.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k6
theorem h7 : HoldL s24 24 W15b198.tableR ((R087.getD 7 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k7 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k7_0) k7_1)
theorem h8 : HoldL s24 24 W15b198.tableR ((R087.getD 8 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k8 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k8_0) k8_1)
theorem h9 : HoldL s24 24 W15b198.tableR ((R087.getD 9 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k9 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k9_0) k9_1)
theorem h10 : HoldL s24 24 W15b198.tableR ((R087.getD 10 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k10 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k10_0) k10_1)
theorem h11 : HoldL s24 24 W15b198.tableR ((R087.getD 11 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k11
theorem h12 : HoldL s24 24 W15b198.tableR ((R087.getD 12 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k12
theorem h13 : HoldL s24 24 W15b198.tableR ((R087.getD 13 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k13
theorem h14 : HoldL s24 24 W15b198.tableR ((R087.getD 14 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) rfl (by decide +kernel) k14

end R087_

open R087_ in
theorem R087_ok : ChunkOK W15b198.tableR kR15N24 R087 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, List.forall_mem_cons.2 ⟨h14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
