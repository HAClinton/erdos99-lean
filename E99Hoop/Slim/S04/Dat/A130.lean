import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.KA32_m7_768
import E99Hoop.Slim.S02.KRoom32
import E99Hoop.Slim.S04.Dat.B7D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A130: 4 levels of table A, layout m7_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A130_

theorem k0 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 13 6 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 0 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 1 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 2 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 3 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 4 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 5 ((A130.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 9 14 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 0 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 1 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 2 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 3 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 4 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 5 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_6 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 6 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_7 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 7 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_8 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 8 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_9 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 9 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_10 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 10 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_11 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 11 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_12 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 12 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_13 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 13 ((A130.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 13 6 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 0 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 1 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 2 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 3 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 4 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 13 5 ((A130.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 9 14 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 0 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 1 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 2 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 3 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 4 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 5 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_6 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 6 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_7 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 7 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_8 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 8 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_9 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 9 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_10 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 10 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_11 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 11 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_12 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 12 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_13 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 13 ((A130.getD 3 []).map PanE.p) = true := by decide +kernel
theorem errs : errsB kA15N32 A130.flatten = true := by decide +kernel

theorem h0 : HoldL s32 32 W15b198.tableA ((A130.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4) k0_5)
theorem h1 : HoldL s32 32 W15b198.tableA ((A130.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4) k1_5) k1_6) k1_7) k1_8) k1_9) k1_10) k1_11) k1_12) k1_13)
theorem h2 : HoldL s32 32 W15b198.tableA ((A130.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4) k2_5)
theorem h3 : HoldL s32 32 W15b198.tableA ((A130.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2) k3_3) k3_4) k3_5) k3_6) k3_7) k3_8) k3_9) k3_10) k3_11) k3_12) k3_13)

end A130_

open A130_ in
theorem A130_ok : ChunkG s32 32 W15b198.tableA kA15N32 A130 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
