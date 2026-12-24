import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K32_A_h9_768
import E99Hoop.Slim.S02.KTip
import E99Hoop.Slim.S04.Dat.B7D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A145: 2 levels of table A, layout h9_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A145_

theorem k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 2 45 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 0 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 1 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 2 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 3 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 4 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_5 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 5 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_6 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 6 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_7 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 7 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_8 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 8 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_9 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 9 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_10 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 10 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_11 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 11 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_12 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 12 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_13 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 13 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_14 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 14 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_15 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 15 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_16 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 16 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_17 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 17 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_18 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 18 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_19 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 19 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_20 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 20 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_21 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 21 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_22 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 22 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_23 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 23 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_24 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 24 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_25 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 25 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_26 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 26 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_27 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 27 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_28 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 28 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_29 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 29 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_30 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 30 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_31 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 31 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_32 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 32 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_33 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 33 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_34 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 34 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_35 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 35 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_36 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 36 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_37 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 37 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_38 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 38 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_39 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 39 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_40 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 40 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_41 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 41 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_42 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 42 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_43 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 43 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_44 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 2 44 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 7 3 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 7 0 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 7 1 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 7 2 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel
theorem errs : errsB kA15N32 A145.flatten = true := by decide +kernel

theorem h0 : HoldL s32 32 W15b198.tableA ((A145.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4) k0_5) k0_6) k0_7) k0_8) k0_9) k0_10) k0_11) k0_12) k0_13) k0_14) k0_15) k0_16) k0_17) k0_18) k0_19) k0_20) k0_21) k0_22) k0_23) k0_24) k0_25) k0_26) k0_27) k0_28) k0_29) k0_30) k0_31) k0_32) k0_33) k0_34) k0_35) k0_36) k0_37) k0_38) k0_39) k0_40) k0_41) k0_42) k0_43) k0_44)
theorem h1 : HoldL s32 32 W15b198.tableA ((A145.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2)

end A145_

open A145_ in
theorem A145_ok : ChunkG s32 32 W15b198.tableA kA15N32 A145 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, fun _ h => absurd h List.not_mem_nil⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
