import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.K_A_m7_384
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B2D
import E99Hoop.Slim.S04.Dat.A018p1
import E99Hoop.Slim.S04.Dat.A018p2

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A018: 14 levels of table A, layout m7_384,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A018_

theorem errs : errsB kA15N24 A018.flatten = true := by decide +kernel

theorem h0 : HoldL s24 24 W15b198.tableA ((A018.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k0
theorem h1 : HoldL s24 24 W15b198.tableA ((A018.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1)
theorem h2 : HoldL s24 24 W15b198.tableA ((A018.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k2
theorem h3 : HoldL s24 24 W15b198.tableA ((A018.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k3
theorem h4 : HoldL s24 24 W15b198.tableA ((A018.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k4
theorem h5 : HoldL s24 24 W15b198.tableA ((A018.getD 5 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k5
theorem h6 : HoldL s24 24 W15b198.tableA ((A018.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k6
theorem h7 : HoldL s24 24 W15b198.tableA ((A018.getD 7 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k7
theorem h8 : HoldL s24 24 W15b198.tableA ((A018.getD 8 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k8
theorem h9 : HoldL s24 24 W15b198.tableA ((A018.getD 9 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k9
theorem h10 : HoldL s24 24 W15b198.tableA ((A018.getD 10 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k10
theorem h11 : HoldL s24 24 W15b198.tableA ((A018.getD 11 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k11
theorem h12 : HoldL s24 24 W15b198.tableA ((A018.getD 12 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k12
theorem h13 : HoldL s24 24 W15b198.tableA ((A018.getD 13 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) rfl (by decide +kernel) k13

end A018_

open A018_ in
theorem A018_ok : ChunkOK W15b198.tableA kA15N24 A018 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, List.forall_mem_cons.2 ⟨h9, List.forall_mem_cons.2 ⟨h10, List.forall_mem_cons.2 ⟨h11, List.forall_mem_cons.2 ⟨h12, List.forall_mem_cons.2 ⟨h13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
