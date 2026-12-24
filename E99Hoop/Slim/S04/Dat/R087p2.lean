import E99Hoop.Slim.S02.LPart
import E99Hoop.Slim.S02.K_R_m7_192
import E99Hoop.Slim.S02.KFast
import E99Hoop.Slim.S04.Dat.B8D

/-! Written by `slimboard/S08/N1/mk_tips.py`; don't edit by hand. Evaluations of the chunk R087, file 2 of 3. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05

namespace E99Hoop.Slim.S04.Dat.R087_

theorem k7 : Slim.S02.Lev.headOK Slim.S02.KR_m7_192.l.P.con.st 270 2 ((R087.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k7_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ 270 0 ((R087.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k7_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ 270 1 ((R087.getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : Slim.S02.Lev.headOK Slim.S02.KR_m7_192.l.P.con.st 289 2 ((R087.getD 8 []).map PanE.p) = true := by decide +kernel
theorem k8_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ 289 0 ((R087.getD 8 []).map PanE.p) = true := by decide +kernel
theorem k8_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ 289 1 ((R087.getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : Slim.S02.Lev.headOK Slim.S02.KR_m7_192.l.P.con.st 297 2 ((R087.getD 9 []).map PanE.p) = true := by decide +kernel
theorem k9_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ 297 0 ((R087.getD 9 []).map PanE.p) = true := by decide +kernel

end E99Hoop.Slim.S04.Dat.R087_
