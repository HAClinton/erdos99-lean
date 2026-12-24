import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_R_m7_768
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B7D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R077: 9 levels of table R, layout m7_768,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R077_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R077.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 19 5 ((R077.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 19 0 ((R077.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 19 1 ((R077.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 19 2 ((R077.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_3 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 19 3 ((R077.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_4 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 19 4 ((R077.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 30 2 ((R077.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 30 0 ((R077.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 30 1 ((R077.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 28 3 ((R077.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 28 0 ((R077.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 28 1 ((R077.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 28 2 ((R077.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R077.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 28 3 ((R077.getD 5 []).map PanE.p) = true := by decide +kernel
theorem k5_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 28 0 ((R077.getD 5 []).map PanE.p) = true := by decide +kernel
theorem k5_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 28 1 ((R077.getD 5 []).map PanE.p) = true := by decide +kernel
theorem k5_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 28 2 ((R077.getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R077.getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 29 3 ((R077.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k7_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 29 0 ((R077.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k7_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 29 1 ((R077.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k7_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 29 2 ((R077.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R077.getD 8 []).map PanE.p) = true := by decide +kernel
theorem errs : errsB kR15N24 R077.flatten = true := by decide +kernel

theorem h0 : HoldL s24 24 W15b198.tableR ((R077.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k0
theorem h1 : HoldL s24 24 W15b198.tableR ((R077.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4)
theorem h2 : HoldL s24 24 W15b198.tableR ((R077.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1)
theorem h3 : HoldL s24 24 W15b198.tableR ((R077.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2)
theorem h4 : HoldL s24 24 W15b198.tableR ((R077.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k4
theorem h5 : HoldL s24 24 W15b198.tableR ((R077.getD 5 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k5 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k5_0) k5_1) k5_2)
theorem h6 : HoldL s24 24 W15b198.tableR ((R077.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k6
theorem h7 : HoldL s24 24 W15b198.tableR ((R077.getD 7 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k7 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k7_0) k7_1) k7_2)
theorem h8 : HoldL s24 24 W15b198.tableR ((R077.getD 8 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k8

end R077_

open R077_ in
theorem R077_ok : ChunkOK W15b198.tableR kR15N24 R077 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
