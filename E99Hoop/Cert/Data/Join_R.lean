import E99Hoop.Cert.TreeCheck
import E99Hoop.Cert.Data.T_R_00
import E99Hoop.Cert.Data.T_R_01
import E99Hoop.Cert.Data.T_R_02
import E99Hoop.Cert.Data.T_R_03
import E99Hoop.Cert.Data.T_R_04
import E99Hoop.Cert.Data.T_R_05
import E99Hoop.Cert.Data.T_R_06
import E99Hoop.Cert.Data.T_R_07
import E99Hoop.Cert.Data.T_R_08
import E99Hoop.Cert.Data.T_R_09
import E99Hoop.Cert.Data.T_R_10
import E99Hoop.Cert.Data.T_R_11
import E99Hoop.Cert.Data.T_R_12
import E99Hoop.Cert.Data.T_R_13
import E99Hoop.Cert.Data.T_R_14
import E99Hoop.Cert.Data.T_R_15
import E99Hoop.Cert.Data.T_R_16
import E99Hoop.Cert.Data.T_R_17
import E99Hoop.Cert.Data.T_R_18
import E99Hoop.Cert.Data.T_R_19
import E99Hoop.Cert.Data.T_R_20
import E99Hoop.Cert.Data.T_R_21
import E99Hoop.Cert.Data.T_R_22
import E99Hoop.Cert.Data.T_R_23
import E99Hoop.Cert.Data.T_R_24
import E99Hoop.Cert.Data.T_R_25
import E99Hoop.Cert.Data.T_R_26
import E99Hoop.Cert.Data.T_R_27
import E99Hoop.Cert.Data.T_R_28
import E99Hoop.Cert.Data.T_R_29
import E99Hoop.Cert.Data.T_R_30
import E99Hoop.Cert.Data.T_R_31

/-! The 32 slabs of Table R together. Written by `cert/hj/gen_slabs.py`. -/

set_option maxRecDepth 100000

namespace E99Hoop.PairCert

theorem slabR00 (h : Held (tableR.map IntWave.toCoef) constR glR00) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 0) := slab_ok (i := 0) lR_is h okR00
theorem slabR01 (h : Held (tableR.map IntWave.toCoef) constR glR01) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 1) := slab_ok (i := 1) lR_is h okR01
theorem slabR02 (h : Held (tableR.map IntWave.toCoef) constR glR02) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 2) := slab_ok (i := 2) lR_is h okR02
theorem slabR03 (h : Held (tableR.map IntWave.toCoef) constR glR03) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 3) := slab_ok (i := 3) lR_is h okR03
theorem slabR04 (h : Held (tableR.map IntWave.toCoef) constR glR04) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 4) := slab_ok (i := 4) lR_is h okR04
theorem slabR05 (h : Held (tableR.map IntWave.toCoef) constR glR05) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 5) := slab_ok (i := 5) lR_is h okR05
theorem slabR06 (h : Held (tableR.map IntWave.toCoef) constR glR06) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 6) := slab_ok (i := 6) lR_is h okR06
theorem slabR07 (h : Held (tableR.map IntWave.toCoef) constR glR07) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 7) := slab_ok (i := 7) lR_is h okR07
theorem slabR08 (h : Held (tableR.map IntWave.toCoef) constR glR08) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 8) := slab_ok (i := 8) lR_is h okR08
theorem slabR09 (h : Held (tableR.map IntWave.toCoef) constR glR09) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 9) := slab_ok (i := 9) lR_is h okR09
theorem slabR10 (h : Held (tableR.map IntWave.toCoef) constR glR10) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 10) := slab_ok (i := 10) lR_is h okR10
theorem slabR11 (h : Held (tableR.map IntWave.toCoef) constR glR11) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 11) := slab_ok (i := 11) lR_is h okR11
theorem slabR12 (h : Held (tableR.map IntWave.toCoef) constR glR12) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 12) := slab_ok (i := 12) lR_is h okR12
theorem slabR13 (h : Held (tableR.map IntWave.toCoef) constR glR13) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 13) := slab_ok (i := 13) lR_is h okR13
theorem slabR14 (h : Held (tableR.map IntWave.toCoef) constR glR14) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 14) := slab_ok (i := 14) lR_is h okR14
theorem slabR15 (h : Held (tableR.map IntWave.toCoef) constR glR15) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 15) := slab_ok (i := 15) lR_is h okR15
theorem slabR16 (h : Held (tableR.map IntWave.toCoef) constR glR16) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 16) := slab_ok (i := 16) lR_is h okR16
theorem slabR17 (h : Held (tableR.map IntWave.toCoef) constR glR17) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 17) := slab_ok (i := 17) lR_is h okR17
theorem slabR18 (h : Held (tableR.map IntWave.toCoef) constR glR18) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 18) := slab_ok (i := 18) lR_is h okR18
theorem slabR19 (h : Held (tableR.map IntWave.toCoef) constR glR19) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 19) := slab_ok (i := 19) lR_is h okR19
theorem slabR20 (h : Held (tableR.map IntWave.toCoef) constR glR20) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 20) := slab_ok (i := 20) lR_is h okR20
theorem slabR21 (h : Held (tableR.map IntWave.toCoef) constR glR21) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 21) := slab_ok (i := 21) lR_is h okR21
theorem slabR22 (h : Held (tableR.map IntWave.toCoef) constR glR22) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 22) := slab_ok (i := 22) lR_is h okR22
theorem slabR23 (h : Held (tableR.map IntWave.toCoef) constR glR23) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 23) := slab_ok (i := 23) lR_is h okR23
theorem slabR24 (h : Held (tableR.map IntWave.toCoef) constR glR24) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 24) := slab_ok (i := 24) lR_is h okR24
theorem slabR25 (h : Held (tableR.map IntWave.toCoef) constR glR25) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 25) := slab_ok (i := 25) lR_is h okR25
theorem slabR26 (h : Held (tableR.map IntWave.toCoef) constR glR26) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 26) := slab_ok (i := 26) lR_is h okR26
theorem slabR27 (h : Held (tableR.map IntWave.toCoef) constR glR27) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 27) := slab_ok (i := 27) lR_is h okR27
theorem slabR28 (h : Held (tableR.map IntWave.toCoef) constR glR28) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 28) := slab_ok (i := 28) lR_is h okR28
theorem slabR29 (h : Held (tableR.map IntWave.toCoef) constR glR29) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 29) := slab_ok (i := 29) lR_is h okR29
theorem slabR30 (h : Held (tableR.map IntWave.toCoef) constR glR30) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 30) := slab_ok (i := 30) lR_is h okR30
theorem slabR31 (h : Held (tableR.map IntWave.toCoef) constR glR31) : ∃ T : Tree, T.OK (GridMargin (tableR.map IntWave.toCoef) constR) constR 64 (slabBox 31) := slab_ok (i := 31) lR_is h okR31

/-- **Table R: the certificate from the groups.** -/
theorem certificate_R_of_held
    (h0 : Held (tableR.map IntWave.toCoef) constR glR00)
    (h1 : Held (tableR.map IntWave.toCoef) constR glR01)
    (h2 : Held (tableR.map IntWave.toCoef) constR glR02)
    (h3 : Held (tableR.map IntWave.toCoef) constR glR03)
    (h4 : Held (tableR.map IntWave.toCoef) constR glR04)
    (h5 : Held (tableR.map IntWave.toCoef) constR glR05)
    (h6 : Held (tableR.map IntWave.toCoef) constR glR06)
    (h7 : Held (tableR.map IntWave.toCoef) constR glR07)
    (h8 : Held (tableR.map IntWave.toCoef) constR glR08)
    (h9 : Held (tableR.map IntWave.toCoef) constR glR09)
    (h10 : Held (tableR.map IntWave.toCoef) constR glR10)
    (h11 : Held (tableR.map IntWave.toCoef) constR glR11)
    (h12 : Held (tableR.map IntWave.toCoef) constR glR12)
    (h13 : Held (tableR.map IntWave.toCoef) constR glR13)
    (h14 : Held (tableR.map IntWave.toCoef) constR glR14)
    (h15 : Held (tableR.map IntWave.toCoef) constR glR15)
    (h16 : Held (tableR.map IntWave.toCoef) constR glR16)
    (h17 : Held (tableR.map IntWave.toCoef) constR glR17)
    (h18 : Held (tableR.map IntWave.toCoef) constR glR18)
    (h19 : Held (tableR.map IntWave.toCoef) constR glR19)
    (h20 : Held (tableR.map IntWave.toCoef) constR glR20)
    (h21 : Held (tableR.map IntWave.toCoef) constR glR21)
    (h22 : Held (tableR.map IntWave.toCoef) constR glR22)
    (h23 : Held (tableR.map IntWave.toCoef) constR glR23)
    (h24 : Held (tableR.map IntWave.toCoef) constR glR24)
    (h25 : Held (tableR.map IntWave.toCoef) constR glR25)
    (h26 : Held (tableR.map IntWave.toCoef) constR glR26)
    (h27 : Held (tableR.map IntWave.toCoef) constR glR27)
    (h28 : Held (tableR.map IntWave.toCoef) constR glR28)
    (h29 : Held (tableR.map IntWave.toCoef) constR glR29)
    (h30 : Held (tableR.map IntWave.toCoef) constR glR30)
    (h31 : Held (tableR.map IntWave.toCoef) constR glR31)
    : Certificate (tableR.map IntWave.toCoef) constR := by
  refine certificate_of_slabs (w := 64) ?_ (tip_ok lR_is h31 tipR)
  intro i hi
  interval_cases i
  · exact slabR00 h0
  · exact slabR01 h1
  · exact slabR02 h2
  · exact slabR03 h3
  · exact slabR04 h4
  · exact slabR05 h5
  · exact slabR06 h6
  · exact slabR07 h7
  · exact slabR08 h8
  · exact slabR09 h9
  · exact slabR10 h10
  · exact slabR11 h11
  · exact slabR12 h12
  · exact slabR13 h13
  · exact slabR14 h14
  · exact slabR15 h15
  · exact slabR16 h16
  · exact slabR17 h17
  · exact slabR18 h18
  · exact slabR19 h19
  · exact slabR20 h20
  · exact slabR21 h21
  · exact slabR22 h22
  · exact slabR23 h23
  · exact slabR24 h24
  · exact slabR25 h25
  · exact slabR26 h26
  · exact slabR27 h27
  · exact slabR28 h28
  · exact slabR29 h29
  · exact slabR30 h30
  · exact slabR31 h31

end E99Hoop.PairCert
