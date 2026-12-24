import E99Hoop.Cert.TreeCheck
import E99Hoop.Cert.Data.T_A_00
import E99Hoop.Cert.Data.T_A_01
import E99Hoop.Cert.Data.T_A_02
import E99Hoop.Cert.Data.T_A_03
import E99Hoop.Cert.Data.T_A_04
import E99Hoop.Cert.Data.T_A_05
import E99Hoop.Cert.Data.T_A_06
import E99Hoop.Cert.Data.T_A_07
import E99Hoop.Cert.Data.T_A_08
import E99Hoop.Cert.Data.T_A_09
import E99Hoop.Cert.Data.T_A_10
import E99Hoop.Cert.Data.T_A_11
import E99Hoop.Cert.Data.T_A_12
import E99Hoop.Cert.Data.T_A_13
import E99Hoop.Cert.Data.T_A_14
import E99Hoop.Cert.Data.T_A_15
import E99Hoop.Cert.Data.T_A_16
import E99Hoop.Cert.Data.T_A_17
import E99Hoop.Cert.Data.T_A_18
import E99Hoop.Cert.Data.T_A_19
import E99Hoop.Cert.Data.T_A_20
import E99Hoop.Cert.Data.T_A_21
import E99Hoop.Cert.Data.T_A_22
import E99Hoop.Cert.Data.T_A_23
import E99Hoop.Cert.Data.T_A_24
import E99Hoop.Cert.Data.T_A_25
import E99Hoop.Cert.Data.T_A_26
import E99Hoop.Cert.Data.T_A_27
import E99Hoop.Cert.Data.T_A_28
import E99Hoop.Cert.Data.T_A_29
import E99Hoop.Cert.Data.T_A_30
import E99Hoop.Cert.Data.T_A_31

/-! The 32 slabs of Table A together. Written by `cert/hj/gen_slabs.py`. -/

set_option maxRecDepth 100000

namespace E99Hoop.PairCert

theorem slabA00 (h : Held (tableA.map IntWave.toCoef) constA glA00) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 0) := slab_ok (i := 0) lA_is h okA00
theorem slabA01 (h : Held (tableA.map IntWave.toCoef) constA glA01) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 1) := slab_ok (i := 1) lA_is h okA01
theorem slabA02 (h : Held (tableA.map IntWave.toCoef) constA glA02) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 2) := slab_ok (i := 2) lA_is h okA02
theorem slabA03 (h : Held (tableA.map IntWave.toCoef) constA glA03) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 3) := slab_ok (i := 3) lA_is h okA03
theorem slabA04 (h : Held (tableA.map IntWave.toCoef) constA glA04) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 4) := slab_ok (i := 4) lA_is h okA04
theorem slabA05 (h : Held (tableA.map IntWave.toCoef) constA glA05) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 5) := slab_ok (i := 5) lA_is h okA05
theorem slabA06 (h : Held (tableA.map IntWave.toCoef) constA glA06) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 6) := slab_ok (i := 6) lA_is h okA06
theorem slabA07 (h : Held (tableA.map IntWave.toCoef) constA glA07) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 7) := slab_ok (i := 7) lA_is h okA07
theorem slabA08 (h : Held (tableA.map IntWave.toCoef) constA glA08) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 8) := slab_ok (i := 8) lA_is h okA08
theorem slabA09 (h : Held (tableA.map IntWave.toCoef) constA glA09) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 9) := slab_ok (i := 9) lA_is h okA09
theorem slabA10 (h : Held (tableA.map IntWave.toCoef) constA glA10) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 10) := slab_ok (i := 10) lA_is h okA10
theorem slabA11 (h : Held (tableA.map IntWave.toCoef) constA glA11) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 11) := slab_ok (i := 11) lA_is h okA11
theorem slabA12 (h : Held (tableA.map IntWave.toCoef) constA glA12) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 12) := slab_ok (i := 12) lA_is h okA12
theorem slabA13 (h : Held (tableA.map IntWave.toCoef) constA glA13) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 13) := slab_ok (i := 13) lA_is h okA13
theorem slabA14 (h : Held (tableA.map IntWave.toCoef) constA glA14) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 14) := slab_ok (i := 14) lA_is h okA14
theorem slabA15 (h : Held (tableA.map IntWave.toCoef) constA glA15) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 15) := slab_ok (i := 15) lA_is h okA15
theorem slabA16 (h : Held (tableA.map IntWave.toCoef) constA glA16) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 16) := slab_ok (i := 16) lA_is h okA16
theorem slabA17 (h : Held (tableA.map IntWave.toCoef) constA glA17) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 17) := slab_ok (i := 17) lA_is h okA17
theorem slabA18 (h : Held (tableA.map IntWave.toCoef) constA glA18) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 18) := slab_ok (i := 18) lA_is h okA18
theorem slabA19 (h : Held (tableA.map IntWave.toCoef) constA glA19) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 19) := slab_ok (i := 19) lA_is h okA19
theorem slabA20 (h : Held (tableA.map IntWave.toCoef) constA glA20) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 20) := slab_ok (i := 20) lA_is h okA20
theorem slabA21 (h : Held (tableA.map IntWave.toCoef) constA glA21) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 21) := slab_ok (i := 21) lA_is h okA21
theorem slabA22 (h : Held (tableA.map IntWave.toCoef) constA glA22) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 22) := slab_ok (i := 22) lA_is h okA22
theorem slabA23 (h : Held (tableA.map IntWave.toCoef) constA glA23) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 23) := slab_ok (i := 23) lA_is h okA23
theorem slabA24 (h : Held (tableA.map IntWave.toCoef) constA glA24) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 24) := slab_ok (i := 24) lA_is h okA24
theorem slabA25 (h : Held (tableA.map IntWave.toCoef) constA glA25) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 25) := slab_ok (i := 25) lA_is h okA25
theorem slabA26 (h : Held (tableA.map IntWave.toCoef) constA glA26) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 26) := slab_ok (i := 26) lA_is h okA26
theorem slabA27 (h : Held (tableA.map IntWave.toCoef) constA glA27) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 27) := slab_ok (i := 27) lA_is h okA27
theorem slabA28 (h : Held (tableA.map IntWave.toCoef) constA glA28) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 28) := slab_ok (i := 28) lA_is h okA28
theorem slabA29 (h : Held (tableA.map IntWave.toCoef) constA glA29) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 29) := slab_ok (i := 29) lA_is h okA29
theorem slabA30 (h : Held (tableA.map IntWave.toCoef) constA glA30) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 30) := slab_ok (i := 30) lA_is h okA30
theorem slabA31 (h : Held (tableA.map IntWave.toCoef) constA glA31) : ∃ T : Tree, T.OK (GridMargin (tableA.map IntWave.toCoef) constA) constA 16 (slabBox 31) := slab_ok (i := 31) lA_is h okA31

/-- **Table A: the certificate from the groups.** -/
theorem certificate_A_of_held
    (h0 : Held (tableA.map IntWave.toCoef) constA glA00)
    (h1 : Held (tableA.map IntWave.toCoef) constA glA01)
    (h2 : Held (tableA.map IntWave.toCoef) constA glA02)
    (h3 : Held (tableA.map IntWave.toCoef) constA glA03)
    (h4 : Held (tableA.map IntWave.toCoef) constA glA04)
    (h5 : Held (tableA.map IntWave.toCoef) constA glA05)
    (h6 : Held (tableA.map IntWave.toCoef) constA glA06)
    (h7 : Held (tableA.map IntWave.toCoef) constA glA07)
    (h8 : Held (tableA.map IntWave.toCoef) constA glA08)
    (h9 : Held (tableA.map IntWave.toCoef) constA glA09)
    (h10 : Held (tableA.map IntWave.toCoef) constA glA10)
    (h11 : Held (tableA.map IntWave.toCoef) constA glA11)
    (h12 : Held (tableA.map IntWave.toCoef) constA glA12)
    (h13 : Held (tableA.map IntWave.toCoef) constA glA13)
    (h14 : Held (tableA.map IntWave.toCoef) constA glA14)
    (h15 : Held (tableA.map IntWave.toCoef) constA glA15)
    (h16 : Held (tableA.map IntWave.toCoef) constA glA16)
    (h17 : Held (tableA.map IntWave.toCoef) constA glA17)
    (h18 : Held (tableA.map IntWave.toCoef) constA glA18)
    (h19 : Held (tableA.map IntWave.toCoef) constA glA19)
    (h20 : Held (tableA.map IntWave.toCoef) constA glA20)
    (h21 : Held (tableA.map IntWave.toCoef) constA glA21)
    (h22 : Held (tableA.map IntWave.toCoef) constA glA22)
    (h23 : Held (tableA.map IntWave.toCoef) constA glA23)
    (h24 : Held (tableA.map IntWave.toCoef) constA glA24)
    (h25 : Held (tableA.map IntWave.toCoef) constA glA25)
    (h26 : Held (tableA.map IntWave.toCoef) constA glA26)
    (h27 : Held (tableA.map IntWave.toCoef) constA glA27)
    (h28 : Held (tableA.map IntWave.toCoef) constA glA28)
    (h29 : Held (tableA.map IntWave.toCoef) constA glA29)
    (h30 : Held (tableA.map IntWave.toCoef) constA glA30)
    (h31 : Held (tableA.map IntWave.toCoef) constA glA31)
    : Certificate (tableA.map IntWave.toCoef) constA := by
  refine certificate_of_slabs (w := 16) ?_ (tip_ok lA_is h31 tipA)
  intro i hi
  interval_cases i
  · exact slabA00 h0
  · exact slabA01 h1
  · exact slabA02 h2
  · exact slabA03 h3
  · exact slabA04 h4
  · exact slabA05 h5
  · exact slabA06 h6
  · exact slabA07 h7
  · exact slabA08 h8
  · exact slabA09 h9
  · exact slabA10 h10
  · exact slabA11 h11
  · exact slabA12 h12
  · exact slabA13 h13
  · exact slabA14 h14
  · exact slabA15 h15
  · exact slabA16 h16
  · exact slabA17 h17
  · exact slabA18 h18
  · exact slabA19 h19
  · exact slabA20 h20
  · exact slabA21 h21
  · exact slabA22 h22
  · exact slabA23 h23
  · exact slabA24 h24
  · exact slabA25 h25
  · exact slabA26 h26
  · exact slabA27 h27
  · exact slabA28 h28
  · exact slabA29 h29
  · exact slabA30 h30
  · exact slabA31 h31

end E99Hoop.PairCert
