import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_R_m7_768
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.S04.Dat.R081p1
import E99Hoop.Slim.S04.Dat.R081p2

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R081: 5 levels of table R, layout m7_768,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R081_

theorem errs : errsB kR15N24 R081.flatten = true := by decide +kernel

theorem h0 : HoldL s24 24 W15b198.tableR ((R081.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4) k0_5) k0_6) k0_7) k0_8) k0_9)
theorem h1 : HoldL s24 24 W15b198.tableR ((R081.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4) k1_5) k1_6) k1_7) k1_8)
theorem h2 : HoldL s24 24 W15b198.tableR ((R081.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4) k2_5) k2_6) k2_7) k2_8) k2_9) k2_10) k2_11) k2_12) k2_13) k2_14) k2_15) k2_16) k2_17) k2_18) k2_19) k2_20) k2_21) k2_22) k2_23) k2_24) k2_25) k2_26)
theorem h3 : HoldL s24 24 W15b198.tableR ((R081.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2) k3_3) k3_4) k3_5) k3_6)
theorem h4 : HoldL s24 24 W15b198.tableR ((R081.getD 4 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k4 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k4_0) k4_1) k4_2) k4_3) k4_4)

end R081_

open R081_ in
theorem R081_ok : ChunkOK W15b198.tableR kR15N24 R081 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
