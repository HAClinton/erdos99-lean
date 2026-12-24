import E99Hoop.Cert.GroupSound
import E99Hoop.Cert.SmallTab
import E99Hoop.Cert.CircTab
import E99Hoop.Cert.KernelS
import E99Hoop.Cert.Data.S_A_f9_6144
import E99Hoop.Cert.Data.C_A_f9_6144_00
import E99Hoop.Cert.Data.C_A_f9_6144_01
import E99Hoop.Cert.Data.C_A_f9_6144_02
import E99Hoop.Cert.Data.C_A_f9_6144_03

/-! The layout A_f9_6144: its literal tables are right (`tab_ok`), so two kernel checks give the margins of a group (`hold`). -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.PairCert.A_f9_6144

theorem circ_all : ∀ x ∈ [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 8), (96, 8), (104, 8), (112, 8), (120, 8), (128, 8), (136, 8), (144, 8), (152, 8), (160, 8), (168, 8), (176, 8), (184, 8)], circOK par cwA circ x.1 x.2 = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨circ_p0, circ_p1, circ_p2, circ_p3, circ_p4, circ_p5, circ_p6, circ_p7, circ_p8, circ_p9, circ_p10, circ_p11, circ_p12, circ_p13, circ_p14, circ_p15, circ_p16, circ_p17, circ_p18, circ_p19, circ_p20, circ_p21, circ_p22, circ_p23⟩
/-- The two fields of `TabOK` about the circle table. -/
theorem circ_tab (hP : par.Good) : (∃ td : Dig, CircHolds par (wavesOf (groupsW tableA)) circ td ∧ CircBd par (wavesOf (groupsW tableA)) td ∧ CircOK par (groupsW tableA) td) ∧
    ∀ i : ℕ, ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w (2 * Real.pi * i / par.nn)‖).sum ≤ 3 / 10 :=
  circ_A par circ _ hP (by decide +kernel) circ_shape circ_all (by decide +kernel)

theorem good : par.Good := by constructor <;> decide +kernel

theorem groups_ok : glob.groups = wavesOf (groupsW tableA) := wavesOf_A.symm

theorem tab_ok : TabOK tableA constA par glob circ xs (1 / 2) (3 / 10) 3748746283 := by
  have h := circ_tab good
  exact tabOK_A (by norm_num) groups_ok small_ok (by rw [groups_ok]; exact h.1) h.2

theorem con_eq : con = Par.con par := Par.conS_eq par

theorem hold {rho : ℕ} {g : Group} {ms : List ℕ} (h1 : groupOK con glob circ xs g = true) (h2 : realOK par kA 3748746283 rho g ms = true) :
    ∀ s ∈ shs g ms, s.Holds (tableA.map IntWave.toCoef) constA := by
  rw [con_eq] at h1
  exact group_A tab_ok h1 h2

end E99Hoop.PairCert.A_f9_6144
