import E99Hoop.Slim.W6.LevZ
import E99Hoop.Slim.S04.Dat.R000
import E99Hoop.Slim.S04.Dat.R001
import E99Hoop.Slim.S04.Dat.R002
import E99Hoop.Slim.S04.Dat.R003
import E99Hoop.Slim.S04.Dat.R004
import E99Hoop.Slim.S04.Dat.R005
import E99Hoop.Slim.S04.Dat.R006
import E99Hoop.Slim.S04.Dat.R007
import E99Hoop.Slim.S04.Dat.R008
import E99Hoop.Slim.S04.Dat.R009
import E99Hoop.Slim.S04.Dat.R010
import E99Hoop.Slim.S04.Dat.R011
import E99Hoop.Slim.S04.Dat.R012
import E99Hoop.Slim.S04.Dat.R013
import E99Hoop.Slim.S04.Dat.R014
import E99Hoop.Slim.S04.Dat.R015
import E99Hoop.Slim.S04.Dat.R016
import E99Hoop.Slim.S04.Dat.R017
import E99Hoop.Slim.S04.Dat.R018
import E99Hoop.Slim.S04.Dat.R019
import E99Hoop.Slim.S04.Dat.R020
import E99Hoop.Slim.S04.Dat.R021
import E99Hoop.Slim.S04.Dat.R022
import E99Hoop.Slim.S04.Dat.R023
import E99Hoop.Slim.S04.Dat.R024
import E99Hoop.Slim.S04.Dat.R025
import E99Hoop.Slim.S04.Dat.R026
import E99Hoop.Slim.S04.Dat.R027
import E99Hoop.Slim.S04.Dat.R028
import E99Hoop.Slim.S04.Dat.R029
import E99Hoop.Slim.S04.Dat.R030
import E99Hoop.Slim.S04.Dat.R031
import E99Hoop.Slim.S04.Dat.R032
import E99Hoop.Slim.S04.Dat.R033
import E99Hoop.Slim.S04.Dat.R034
import E99Hoop.Slim.S04.Dat.R035
import E99Hoop.Slim.S04.Dat.R036
import E99Hoop.Slim.S04.Dat.R037
import E99Hoop.Slim.S04.Dat.R038
import E99Hoop.Slim.S04.Dat.R039
import E99Hoop.Slim.S04.Dat.R040
import E99Hoop.Slim.S04.Dat.R041
import E99Hoop.Slim.S04.Dat.R042
import E99Hoop.Slim.S04.Dat.R043
import E99Hoop.Slim.S04.Dat.R044
import E99Hoop.Slim.S04.Dat.R045
import E99Hoop.Slim.S04.Dat.R047
import E99Hoop.Slim.S04.Dat.R048
import E99Hoop.Slim.S04.Dat.R049
import E99Hoop.Slim.S04.Dat.R050
import E99Hoop.Slim.S04.Dat.R051
import E99Hoop.Slim.S04.Dat.R052
import E99Hoop.Slim.S04.Dat.R053
import E99Hoop.Slim.S04.Dat.R054
import E99Hoop.Slim.S04.Dat.R055
import E99Hoop.Slim.S04.Dat.R056
import E99Hoop.Slim.S04.Dat.R057
import E99Hoop.Slim.S04.Dat.R058
import E99Hoop.Slim.S04.Dat.R059
import E99Hoop.Slim.S04.Dat.R060
import E99Hoop.Slim.S04.Dat.R061
import E99Hoop.Slim.S04.Dat.R062
import E99Hoop.Slim.S04.Dat.R065
import E99Hoop.Slim.S04.Dat.R066
import E99Hoop.Slim.S04.Dat.R067
import E99Hoop.Slim.S04.Dat.R068
import E99Hoop.Slim.S04.Dat.R069
import E99Hoop.Slim.S04.Dat.R071
import E99Hoop.Slim.S04.Dat.R072
import E99Hoop.Slim.S04.Dat.R073
import E99Hoop.Slim.S04.Dat.R076
import E99Hoop.Slim.S04.Dat.R077
import E99Hoop.Slim.S04.Dat.R078
import E99Hoop.Slim.S04.Dat.R079
import E99Hoop.Slim.S04.Dat.R080
import E99Hoop.Slim.S04.Dat.R081
import E99Hoop.Slim.S04.Dat.R082
import E99Hoop.Slim.S04.Dat.R083
import E99Hoop.Slim.S04.Dat.R084
import E99Hoop.Slim.S04.Dat.R085
import E99Hoop.Slim.S04.Dat.R086
import E99Hoop.Slim.S04.Dat.R087

/-!
# The certificate of table R of the floor .198

Written by a script; don't edit by hand. The levels are S04's, each true in the kernel in a file of its chunk; `LevZ.lean` needs only those listed here. No hypothesis is left.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Z

/-- Levels chosen from a chunk hold if all its levels hold. -/
theorem holds_pick {s : List ℤ} {N : ℕ} {T : List IntWave} {c : List (List PanE)} (h : ∀ lev ∈ c, HoldL s N T (lev.map PanE.p)) (ids : List ℕ) :
    ∀ lev ∈ pick c ids, HoldL s N T (lev.map PanE.p) := by
  intro lev hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  rcases Nat.lt_or_ge i c.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    intro p hp
    exact absurd hp List.not_mem_nil

theorem of24 {T : List IntWave} {c : List (List PanE)} (h : ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)) : LevU T false c := by
  simpa [LevU] using h

theorem of32 {T : List IntWave} {c : List (List PanE)} (h : ∀ lev ∈ c, HoldL s32 32 T (lev.map PanE.p)) : LevU T true c := by
  simpa [LevU] using h

theorem levR : ∀ c ∈ LR, LevU W15b198.tableR false c :=
  List.forall_mem_cons.2 ⟨of24 R000_ok.holds, List.forall_mem_cons.2 ⟨of24 R001_ok.holds, List.forall_mem_cons.2 ⟨of24 R002_ok.holds, List.forall_mem_cons.2 ⟨of24 R003_ok.holds, List.forall_mem_cons.2 ⟨of24 R004_ok.holds, List.forall_mem_cons.2 ⟨of24 R005_ok.holds, List.forall_mem_cons.2 ⟨of24 R006_ok.holds, List.forall_mem_cons.2 ⟨of24 R007_ok.holds, List.forall_mem_cons.2 ⟨of24 R008_ok.holds, List.forall_mem_cons.2 ⟨of24 R009_ok.holds, List.forall_mem_cons.2 ⟨of24 R010_ok.holds, List.forall_mem_cons.2 ⟨of24 R011_ok.holds, List.forall_mem_cons.2 ⟨of24 R012_ok.holds, List.forall_mem_cons.2 ⟨of24 R013_ok.holds, List.forall_mem_cons.2 ⟨of24 R014_ok.holds, List.forall_mem_cons.2 ⟨of24 R015_ok.holds, List.forall_mem_cons.2 ⟨of24 R016_ok.holds, List.forall_mem_cons.2 ⟨of24 R017_ok.holds, List.forall_mem_cons.2 ⟨of24 R018_ok.holds, List.forall_mem_cons.2 ⟨of24 R019_ok.holds, List.forall_mem_cons.2 ⟨of24 R020_ok.holds, List.forall_mem_cons.2 ⟨of24 R021_ok.holds, List.forall_mem_cons.2 ⟨of24 R022_ok.holds, List.forall_mem_cons.2 ⟨of24 R023_ok.holds, List.forall_mem_cons.2 ⟨of24 R024_ok.holds, List.forall_mem_cons.2 ⟨of24 R025_ok.holds, List.forall_mem_cons.2 ⟨of24 R026_ok.holds, List.forall_mem_cons.2 ⟨of24 R027_ok.holds, List.forall_mem_cons.2 ⟨of24 R028_ok.holds, List.forall_mem_cons.2 ⟨of24 R029_ok.holds, List.forall_mem_cons.2 ⟨of24 R030_ok.holds, List.forall_mem_cons.2 ⟨of24 R031_ok.holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R032_ok.holds [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]), List.forall_mem_cons.2 ⟨of24 R033_ok.holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R034_ok.holds [0, 1, 3, 5, 6, 7]), List.forall_mem_cons.2 ⟨of24 R035_ok.holds, List.forall_mem_cons.2 ⟨of24 R036_ok.holds, List.forall_mem_cons.2 ⟨of24 R037_ok.holds, List.forall_mem_cons.2 ⟨of24 R038_ok.holds, List.forall_mem_cons.2 ⟨of24 R039_ok.holds, List.forall_mem_cons.2 ⟨of24 R040_ok.holds, List.forall_mem_cons.2 ⟨of24 R041_ok.holds, List.forall_mem_cons.2 ⟨of24 R042_ok.holds, List.forall_mem_cons.2 ⟨of24 R043_ok.holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R044_ok.holds [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]), List.forall_mem_cons.2 ⟨of24 R045_ok.holds, List.forall_mem_cons.2 ⟨of24 R047_ok.holds, List.forall_mem_cons.2 ⟨of24 R048_ok.holds, List.forall_mem_cons.2 ⟨of24 R049_ok.holds, List.forall_mem_cons.2 ⟨of24 R050_ok.holds, List.forall_mem_cons.2 ⟨of24 R051_ok.holds, List.forall_mem_cons.2 ⟨of24 R052_ok.holds, List.forall_mem_cons.2 ⟨of24 R053_ok.holds, List.forall_mem_cons.2 ⟨of24 R054_ok.holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R055_ok.holds [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), List.forall_mem_cons.2 ⟨of24 R056_ok.holds, List.forall_mem_cons.2 ⟨of24 R057_ok.holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R058_ok.holds [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]), List.forall_mem_cons.2 ⟨of24 (holds_pick R059_ok.holds [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), List.forall_mem_cons.2 ⟨of24 R060_ok.holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R061_ok.holds [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14]), List.forall_mem_cons.2 ⟨of24 R062_ok.holds, List.forall_mem_cons.2 ⟨of24 R065_ok.holds, List.forall_mem_cons.2 ⟨of24 R066_holds, List.forall_mem_cons.2 ⟨of24 R067_holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R068_holds [0, 1, 2, 3, 4]), List.forall_mem_cons.2 ⟨of24 (holds_pick R069_holds [5, 6, 7]), List.forall_mem_cons.2 ⟨of24 (holds_pick R071_holds [0, 1, 2, 7, 8]), List.forall_mem_cons.2 ⟨of24 R072_holds, List.forall_mem_cons.2 ⟨of24 R073_holds, List.forall_mem_cons.2 ⟨of24 (holds_pick R076_ok.holds [0, 1]), List.forall_mem_cons.2 ⟨of24 (holds_pick R077_ok.holds [1, 2]), List.forall_mem_cons.2 ⟨of24 (holds_pick R078_holds [0]), List.forall_mem_cons.2 ⟨of24 (holds_pick R079_holds [0]), List.forall_mem_cons.2 ⟨of24 (holds_pick R080_holds [7]), List.forall_mem_cons.2 ⟨of24 (holds_pick R081_ok.holds [2]), List.forall_mem_cons.2 ⟨of24 (holds_pick R082_holds [5]), List.forall_mem_cons.2 ⟨of24 (holds_pick R083_ok.holds [0, 3]), List.forall_mem_cons.2 ⟨of24 R084_ok.holds, List.forall_mem_cons.2 ⟨of24 R085_ok.holds, List.forall_mem_cons.2 ⟨of24 R086_holds, List.forall_mem_cons.2 ⟨of24 R087_ok.holds, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The certificate of table R, no hypothesis.** -/
theorem certR : SortedCert W15b198.phiR := sortedR levR

end E99Hoop.Slim.W6.Z

#print axioms E99Hoop.Slim.W6.Z.certR
