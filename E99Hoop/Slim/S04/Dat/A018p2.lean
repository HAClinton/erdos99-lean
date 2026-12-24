import E99Hoop.Slim.S02.LPart
import E99Hoop.Slim.S02.K_A_m7_384
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B2D

/-! Written by `slimboard/S08/N1/mk_tips.py`; don't edit by hand. Evaluations of the chunk A018, file 2 of 2. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04.Dat.A018_

theorem k6 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 9 []).map PanE.p) = true := by decide +kernel
theorem k10 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 10 []).map PanE.p) = true := by decide +kernel
theorem k11 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 11 []).map PanE.p) = true := by decide +kernel
theorem k12 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 12 []).map PanE.p) = true := by decide +kernel
theorem k13 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 13 []).map PanE.p) = true := by decide +kernel

end E99Hoop.Slim.S04.Dat.A018_
