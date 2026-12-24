import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_R_g9_768
import E99Hoop.Slim.S02.KTip
import E99Hoop.Slim.S04.Dat.B5D
import E99Hoop.Slim.S04.Dat.R073p1
import E99Hoop.Slim.S04.Dat.R073p2
import E99Hoop.Slim.S04.Dat.R073p3

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R073: 7 levels of table R, layout g9_768,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R073_

theorem h0 : HoldL s24 24 W15b198.tableR ((R073.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4) k0_5) k0_6) k0_7) k0_8) k0_9) k0_10) k0_11) k0_12) k0_13) k0_14) k0_15) k0_16) k0_17) k0_18) k0_19) k0_20) k0_21) k0_22) k0_23) k0_24) k0_25) k0_26) k0_27) k0_28) k0_29) k0_30) k0_31) k0_32) k0_33) k0_34)
theorem h1 : HoldL s24 24 W15b198.tableR ((R073.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4) k1_5) k1_6) k1_7) k1_8) k1_9) k1_10) k1_11) k1_12) k1_13) k1_14) k1_15) k1_16) k1_17) k1_18) k1_19) k1_20) k1_21) k1_22) k1_23) k1_24) k1_25) k1_26) k1_27) k1_28) k1_29) k1_30) k1_31) k1_32) k1_33) k1_34)
theorem h2 : HoldL s24 24 W15b198.tableR ((R073.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1)
theorem h3 : HoldL s24 24 W15b198.tableR ((R073.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1)
theorem h4 : HoldL s24 24 W15b198.tableR ((R073.getD 4 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k4 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k4_0) k4_1) k4_2) k4_3) k4_4) k4_5)
theorem h5 : HoldL s24 24 W15b198.tableR ((R073.getD 5 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k5 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k5_0) k5_1) k5_2) k5_3) k5_4) k5_5)
theorem h6 : HoldL s24 24 W15b198.tableR ((R073.getD 6 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k6 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k6_0) k6_1) k6_2) k6_3) k6_4) k6_5)

end R073_

open R073_ in
theorem R073_holds : ∀ lev ∈ R073, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

end E99Hoop.Slim.S04.Dat
