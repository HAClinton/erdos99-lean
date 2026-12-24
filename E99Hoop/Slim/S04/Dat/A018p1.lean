import E99Hoop.Slim.S02.LPart
import E99Hoop.Slim.S02.K_A_m7_384
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B2D

/-! Written by `slimboard/S08/N1/mk_tips.py`; don't edit by hand. Evaluations of the chunk A018, file 1 of 2. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04.Dat.A018_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.KA_m7_384.l.P.con.st 77 2 ((A018.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ 77 0 ((A018.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ 77 1 ((A018.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : Slim.S02.Lev.panOK Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ ((A018.getD 5 []).map PanE.p) = true := by decide +kernel

end E99Hoop.Slim.S04.Dat.A018_
