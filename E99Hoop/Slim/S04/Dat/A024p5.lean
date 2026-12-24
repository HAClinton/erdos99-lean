import E99Hoop.Slim.S02.LPart
import E99Hoop.Slim.S02.K_A_m7_192
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B2D

/-! Written by `slimboard/S08/N1/mk_tips.py`; don't edit by hand. Evaluations of the chunk A024, file 5 of 5. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04.Dat.A024_

theorem k9 : Slim.S02.Lev.headOK Slim.S02.KA_m7_192.l.P.con.st 336 2 ((A024.getD 9 []).map PanE.p) = true := by decide +kernel
theorem k9_0 : Slim.S02.Lev.partOK Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ 336 0 ((A024.getD 9 []).map PanE.p) = true := by decide +kernel
theorem k9_1 : Slim.S02.Lev.partOK Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ 336 1 ((A024.getD 9 []).map PanE.p) = true := by decide +kernel
theorem k10 : Slim.S02.Lev.panOK Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 10 []).map PanE.p) = true := by decide +kernel
theorem k11 : Slim.S02.Lev.panOK Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 11 []).map PanE.p) = true := by decide +kernel
theorem k12 : Slim.S02.Lev.panOK Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 12 []).map PanE.p) = true := by decide +kernel
theorem k13 : Slim.S02.Lev.panOK Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 13 []).map PanE.p) = true := by decide +kernel

end E99Hoop.Slim.S04.Dat.A024_
