import E99Hoop.Price.Closed
import E99Hoop.Wall.Main
import E99Hoop.Wave.Cert
import E99Hoop.Exchange.Main
import E99Hoop.Corner.Main
import E99Hoop.LargeCell.Main
import E99Hoop.Block.Closed
import E99Hoop.RimThirty.Closed
import E99Hoop.Sound.Main

/-!
# What is left of the proof

`erdos_99_of_existsWave`: the statement of Erdős 99 from the wave functions alone (`ExistsWave 0.2044`, certificate A.1 of the text).
`erdos_99_of_remaining`: the same from the two inequalities a kernel check has to supply, one for each table of waves.
`erdos_99_of_certificates`: the same from the two finite certificates themselves (soundness: `E99Hoop/Sound/`).
-/

open scoped EuclideanGeometry

namespace E99Hoop

/-- Every part of the proof but the certificate of the waves is compiled: the statement of Erdős 99 from `ExistsWave 0.2044`. -/
theorem erdos_99_of_existsWave (hw : ExistsWave 0.2044) : type_of% @Erdos99.erdos_99 :=
  erdos_99_of_wave oneLargeCell Corner.commonCorner Close.hoopOfCommonCorner hw exchange_holds (Block.rimPrice hw) (RimThirty.rimPrice30 hw)
    wallBasics_holds wallCert_holds (cStarFloor_of_wave hw) (wallNear30Half_of_wave hw)

/-- Left: the two tables of the certificate of the waves. -/
theorem erdos_99_of_remaining (hR : SortedCert phiR) (hA : SortedCert phiA) : type_of% @Erdos99.erdos_99 :=
  erdos_99_of_existsWave (existsWave_of_sortedCert hR hA)

open PairCert in
/-- Left: one finite certificate for each table, a list of boxes the kernel has to check (push PAIRCERT; both are open). -/
theorem erdos_99_of_certificates
    (cR : Certificate (tableR.map IntWave.toCoef) constR)
    (cA : Certificate (tableA.map IntWave.toCoef) constA) : type_of% @Erdos99.erdos_99 :=
  erdos_99_of_existsWave (Sound.existsWave_of_two_certificates cR cA)

end E99Hoop
