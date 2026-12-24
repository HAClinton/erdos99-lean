import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S02.KA32_m7_384
import E99Hoop.Slim.S02.KRoom32
import E99Hoop.Slim.S04.Dat.B4D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A099: 15 levels of table A, layout m7_384_32. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A099_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 9 []).map PanE.p) = true := by decide +kernel
theorem k10 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 10 []).map PanE.p) = true := by decide +kernel
theorem k11 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 11 []).map PanE.p) = true := by decide +kernel
theorem k12 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 12 []).map PanE.p) = true := by decide +kernel
theorem k13 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 13 []).map PanE.p) = true := by decide +kernel
theorem k14 : Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 14 []).map PanE.p) = true := by decide +kernel
theorem turns : ∀ lev ∈ A099, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n := by decide +kernel
theorem errs : errsB kA15N32 A099.flatten = true := by decide +kernel

theorem all : ∀ lev ∈ A099, Slim.S02.Lev.panOK Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end A099_

theorem A099_ok : ChunkG s32 32 W15b198.tableA kA15N32 A099 := (ChunkG.of Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) rfl A099_.all A099_.turns A099_.errs)

end E99Hoop.Slim.S04.Dat
