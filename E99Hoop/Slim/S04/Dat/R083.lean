import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_R_m7_768
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B7D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R083: 4 levels of table R, layout m7_768,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R083_

theorem k0 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 12 14 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 0 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 1 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 2 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_3 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 3 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_4 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 4 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_5 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 5 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_6 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 6 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_7 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 7 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_8 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 8 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_9 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 9 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_10 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 10 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_11 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 11 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_12 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 12 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_13 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 13 ((R083.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 12 14 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 0 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 1 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 2 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_3 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 3 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_4 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 4 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_5 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 5 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_6 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 6 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_7 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 7 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_8 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 8 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_9 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 9 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_10 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 10 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_11 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 11 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_12 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 12 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_13 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 13 ((R083.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 12 14 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 0 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 1 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 2 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_3 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 3 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_4 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 4 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_5 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 5 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_6 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 6 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_7 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 7 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_8 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 8 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_9 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 9 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_10 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 10 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_11 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 11 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_12 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 12 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_13 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 13 ((R083.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 12 13 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 0 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 1 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 2 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_3 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 3 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_4 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 4 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_5 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 5 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_6 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 6 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_7 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 7 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_8 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 8 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_9 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 9 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_10 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 10 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_11 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 11 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_12 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 12 12 ((R083.getD 3 []).map PanE.p) = true := by decide +kernel
theorem errs : errsB kR15N24 R083.flatten = true := by decide +kernel

theorem h0 : HoldL s24 24 W15b198.tableR ((R083.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4) k0_5) k0_6) k0_7) k0_8) k0_9) k0_10) k0_11) k0_12) k0_13)
theorem h1 : HoldL s24 24 W15b198.tableR ((R083.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4) k1_5) k1_6) k1_7) k1_8) k1_9) k1_10) k1_11) k1_12) k1_13)
theorem h2 : HoldL s24 24 W15b198.tableR ((R083.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4) k2_5) k2_6) k2_7) k2_8) k2_9) k2_10) k2_11) k2_12) k2_13)
theorem h3 : HoldL s24 24 W15b198.tableR ((R083.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2) k3_3) k3_4) k3_5) k3_6) k3_7) k3_8) k3_9) k3_10) k3_11) k3_12)

end R083_

open R083_ in
theorem R083_ok : ChunkOK W15b198.tableR kR15N24 R083 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
