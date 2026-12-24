import E99Hoop.Slim.S08.LevGen
import E99Hoop.Slim.S08.LevPart
import E99Hoop.Slim.S02.KA32_m7_768
import E99Hoop.Slim.S02.KRoom32
import E99Hoop.Slim.S04.Dat.B7D

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A127: 3 levels of table A, layout m7_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A127_

theorem k0 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 8 29 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 0 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 1 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 2 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 3 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 4 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 5 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_6 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 6 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_7 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 7 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_8 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 8 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_9 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 9 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_10 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 10 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_11 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 11 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_12 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 12 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_13 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 13 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_14 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 14 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_15 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 15 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_16 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 16 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_17 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 17 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_18 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 18 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_19 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 19 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_20 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 20 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_21 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 21 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_22 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 22 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_23 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 23 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_24 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 24 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_25 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 25 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_26 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 26 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_27 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 27 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_28 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 28 ((A127.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 9 15 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 0 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 1 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 2 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 3 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 4 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 5 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_6 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 6 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_7 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 7 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_8 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 8 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_9 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 9 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_10 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 10 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_11 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 11 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_12 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 12 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_13 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 13 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_14 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 9 14 ((A127.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 8 29 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 0 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 1 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 2 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 3 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_4 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 4 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_5 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 5 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_6 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 6 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_7 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 7 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_8 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 8 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_9 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 9 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_10 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 10 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_11 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 11 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_12 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 12 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_13 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 13 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_14 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 14 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_15 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 15 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_16 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 16 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_17 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 17 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_18 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 18 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_19 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 19 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_20 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 20 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_21 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 21 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_22 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 22 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_23 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 23 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_24 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 24 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_25 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 25 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_26 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 26 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_27 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 27 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_28 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 8 28 ((A127.getD 2 []).map PanE.p) = true := by decide +kernel
theorem errs : errsB kA15N32 A127.flatten = true := by decide +kernel

theorem h0 : HoldL s32 32 W15b198.tableA ((A127.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4) k0_5) k0_6) k0_7) k0_8) k0_9) k0_10) k0_11) k0_12) k0_13) k0_14) k0_15) k0_16) k0_17) k0_18) k0_19) k0_20) k0_21) k0_22) k0_23) k0_24) k0_25) k0_26) k0_27) k0_28)
theorem h1 : HoldL s32 32 W15b198.tableA ((A127.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4) k1_5) k1_6) k1_7) k1_8) k1_9) k1_10) k1_11) k1_12) k1_13) k1_14)
theorem h2 : HoldL s32 32 W15b198.tableA ((A127.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4) k2_5) k2_6) k2_7) k2_8) k2_9) k2_10) k2_11) k2_12) k2_13) k2_14) k2_15) k2_16) k2_17) k2_18) k2_19) k2_20) k2_21) k2_22) k2_23) k2_24) k2_25) k2_26) k2_27) k2_28)

end A127_

open A127_ in
theorem A127_ok : ChunkG s32 32 W15b198.tableA kA15N32 A127 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
