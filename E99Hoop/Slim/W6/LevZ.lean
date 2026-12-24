import E99Hoop.Slim.W6.CovZR
import E99Hoop.Slim.W6.CovZA
import E99Hoop.Slim.S02.End198B
import E99Hoop.Slim.S04.JoinRay
import E99Hoop.Slim.S04.JoinTip
import E99Hoop.Slim.S04.Tip5Ok
import E99Hoop.Slim.S04.RecsB
import E99Hoop.Slim.S04.Dat.R000D
import E99Hoop.Slim.S04.Dat.R001D
import E99Hoop.Slim.S04.Dat.R002D
import E99Hoop.Slim.S04.Dat.R003D
import E99Hoop.Slim.S04.Dat.R004D
import E99Hoop.Slim.S04.Dat.R005D
import E99Hoop.Slim.S04.Dat.R006D
import E99Hoop.Slim.S04.Dat.R007D
import E99Hoop.Slim.S04.Dat.R008D
import E99Hoop.Slim.S04.Dat.R009D
import E99Hoop.Slim.S04.Dat.R010D
import E99Hoop.Slim.S04.Dat.R011D
import E99Hoop.Slim.S04.Dat.R012D
import E99Hoop.Slim.S04.Dat.R013D
import E99Hoop.Slim.S04.Dat.R014D
import E99Hoop.Slim.S04.Dat.R015D
import E99Hoop.Slim.S04.Dat.B2D
import E99Hoop.Slim.S04.Dat.B3D
import E99Hoop.Slim.S04.Dat.B5D
import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.S04.Dat.B8D
import E99Hoop.Slim.S04.Dat.A000D
import E99Hoop.Slim.S04.Dat.A001D
import E99Hoop.Slim.S04.Dat.A002D
import E99Hoop.Slim.S04.Dat.A003D
import E99Hoop.Slim.S04.Dat.A004D
import E99Hoop.Slim.S04.Dat.A005D
import E99Hoop.Slim.S04.Dat.A006D
import E99Hoop.Slim.S04.Dat.B4D
import E99Hoop.Slim.S04.Dat.B6D

/-!
# Erdős 99 from the truth of the levels that are still needed

Written by a script; don't edit by hand. As `Slim/S04/Dat/Levels198.lean`, but the corners at the zero shape and at the unit triangle are proved by rays (`Slim/W3/`), so 165 of the 2496 panels of both tables are left out.
`LR`, `LA`: the chunks with only the levels that a covering or a ray uses. `erdos_99_of_levelsZ`: the only hypotheses are that those levels hold.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Z

/-- The levels number `ids` of a chunk. -/
def pick (c : List (List PanE)) (ids : List ℕ) : List (List PanE) := ids.map (fun i : ℕ => c.getD i [])

/-- Table R: the chunks, trimmed. -/
def LR : List (List (List PanE)) := [
  R000, R001, R002, R003, R004, R005, R006, R007, R008, R009, R010, R011,
  R012, R013, R014, R015, R016, R017, R018, R019, R020, R021, R022, R023,
  R024, R025, R026, R027, R028, R029, R030, R031, pick R032 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], R033, pick R034 [0, 1, 3, 5, 6, 7], R035,
  R036, R037, R038, R039, R040, R041, R042, R043, pick R044 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], R045, R047, R048,
  R049, R050, R051, R052, R053, R054, pick R055 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], R056, R057, pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], R060,
  pick R061 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], R062, R065, R066, R067, pick R068 [0, 1, 2, 3, 4], pick R069 [5, 6, 7], pick R071 [0, 1, 2, 7, 8], R072, R073, pick R076 [0, 1], pick R077 [1, 2],
  pick R078 [0], pick R079 [0], pick R080 [7], pick R081 [2], pick R082 [5], pick R083 [0, 3], R084, R085, R086, R087]

/-- Table A: the chunks, trimmed; `true`: on 32 positions a side. -/
def LA : List (List (List PanE) × Bool) := [
  (A000, false), (A001, false), (A002, false), (A003, false), (A004, false), (A005, false), (A006, false), (A007, false), (A008, false), (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], false), (A010, false), (A011, false),
  (A012, false), (A013, false), (A014, false), (A015, false), (A016, false), (pick A017 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], false), (A018, false), (A019, false), (A020, false), (A021, false), (A022, true), (A023, true),
  (A024, false), (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13], true), (A026, true), (A027, true), (A028, true), (A029, true), (A030, false), (A031, false), (pick A032 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], false), (A033, false), (A034, false), (A035, false),
  (A036, false), (pick A037 [1, 2, 3, 4], false), (A038, true), (A039, false), (A040, false), (A041, false), (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], false), (A043, true), (A044, true), (A045, false), (A046, true), (A047, true),
  (A048, false), (A049, true), (A050, false), (A051, true), (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], true), (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], false), (A054, false), (A055, true), (A056, true), (A057, true), (A058, true), (A059, false),
  (A060, false), (A061, false), (A062, true), (pick A063 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], false), (A064, false), (A065, true), (A066, true), (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14], true), (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14], false), (A069, false), (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], true), (A071, false),
  (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], true), (A073, false), (A074, true), (A075, true), (A076, false), (pick A077 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], false), (A078, false), (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14], false), (A080, false), (pick A081 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], false), (A082, false), (A083, false),
  (A084, false), (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14], false), (A086, false), (A087, false), (A088, false), (A089, false), (A090, true), (A091, false), (A092, true), (pick A093 [1, 2, 3, 4, 5], false), (A094, true), (A095, true),
  (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8], true), (A097, false), (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], false), (A099, true), (A100, true), (A101, true), (A102, false), (A103, false), (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], false), (A105, false), (pick A106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], false), (A107, true),
  (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9], true), (A109, true), (A110, true), (A112, true), (pick A113 [2, 3, 4, 5, 6, 7, 8], true), (A116, true), (A117, true), (pick A118 [4], true), (A119, true), (A120, true), (pick A121 [0, 1, 2], true), (A122, true),
  (A123, true), (A124, true), (A125, true), (A126, true), (A127, true), (A129, true), (pick A130 [0, 3], true), (pick A131 [0, 1], true), (pick A132 [2], true), (A133, true), (pick A134 [0], true), (pick A135 [2], true),
  (pick A136 [3], true), (pick A138 [2], true), (pick A139 [0], true), (A141, true), (pick A142 [0, 2], true), (pick A144 [3], true), (A145, true)]

/-- The levels of a chunk hold, on 32 (`true`) or 24 positions a side. -/
def LevU (T : List IntWave) (b : Bool) (c : List (List PanE)) : Prop :=
  if b = true then ∀ lev ∈ c, HoldL s32 32 T (lev.map PanE.p) else ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)

/-- The errors of a chunk: the common ones, or those near one of the two tips. -/
noncomputable def errsU (cn : KConst) (K₁ K₂ : Tip5.TipK) (c : List (List PanE)) : Bool :=
  errsB cn c.flatten || (errsTB cn K₁ c.flatten || errsTB cn K₂ c.flatten)

theorem errsU_iff {cn : KConst} {K₁ K₂ : Tip5.TipK} {c : List (List PanE)} (h : errsU cn K₁ K₂ c = true) :
    errsB cn c.flatten = true ∨ errsTB cn K₁ c.flatten = true ∨ errsTB cn K₂ c.flatten = true := by
  unfold errsU at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact Or.inl h
  · exact Or.inr ((Bool.or_eq_true _ _).mp h)

theorem errs_R : LR.all (errsU kR15N24 Tip5.kRunit Tip5.kRzero) = true := by decide +kernel

/-- The errors of a chunk of table A, by its mark. -/
noncomputable def errsM (x : List (List PanE) × Bool) : Bool :=
  match x.2 with
  | false => errsB kA15N24 x.1.flatten
  | true => errsU kA15N32 Tip5.kAunit Tip5.kAzero x.1

theorem errs_A : LA.all errsM = true := by decide +kernel

theorem recs_R : CovZR.recs = recsJ LR := recsJ_of (by decide +kernel)

theorem recs_A : CovZA.recs = recsJ (LA.map Prod.fst) := recsJ_of (by decide +kernel)

/-- The certificate of table R from its levels. -/
theorem sortedR (h : ∀ c ∈ LR, LevU W15b198.tableR false c) : SortedCert W15b198.phiR := by
  refine CovZR.sorted ?_
  rw [recs_R]
  refine claims_recsJ fun c hc => ?_
  have hl : ∀ lev ∈ c, HoldL s24 24 W15b198.tableR (lev.map PanE.p) := by simpa [LevU] using h c hc
  rcases errsU_iff (List.all_eq_true.mp errs_R c hc) with e | e | e
  · exact ChunkOK.claims grid24_R ⟨hl, e⟩
  · exact ChunkT.claims grid24_R Tip5.tipRunit ⟨hl, e⟩
  · exact ChunkT.claims grid24_R Tip5.tipRzero ⟨hl, e⟩

/-- The certificate of table A from its levels. -/
theorem sortedA (h : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1) : SortedCert W15b198.phiA := by
  refine CovZA.sorted ?_
  rw [recs_A]
  refine claims_recsJ fun c hc => ?_
  obtain ⟨⟨c', b⟩, hx, rfl⟩ := List.mem_map.mp hc
  have e := List.all_eq_true.mp errs_A _ hx
  have hl := h _ hx
  cases b with
  | false =>
    have hl' : ∀ lev ∈ c', HoldL s24 24 W15b198.tableA (lev.map PanE.p) := by simpa [LevU] using hl
    exact ChunkOK.claims grid24_A ⟨hl', e⟩
  | true =>
    have hl' : ∀ lev ∈ c', HoldL s32 32 W15b198.tableA (lev.map PanE.p) := by simpa [LevU] using hl
    rcases errsU_iff e with e | e | e
    · exact ChunkG.claims grid32_A ⟨hl', e⟩
    · exact ChunkT.claims grid32_A Tip5.tipAunit ⟨hl', e⟩
    · exact ChunkT.claims grid32_A Tip5.tipAzero ⟨hl', e⟩

/-- **`Erdos99.erdos_99` from the truth of the levels that are still needed.** -/
theorem erdos_99_of_levelsZ (hR : ∀ c ∈ LR, LevU W15b198.tableR false c) (hA : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1) : type_of% @Erdos99.erdos_99 :=
  Slim.S02.End198.erdos_99_of_certs198 (sortedR hR) (sortedA hA)

end E99Hoop.Slim.W6.Z

#print axioms E99Hoop.Slim.W6.Z.erdos_99_of_levelsZ
