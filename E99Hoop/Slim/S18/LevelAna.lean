import E99Hoop.Slim.S18.ArcB
import E99Hoop.Slim.S18.CellLe
import E99Hoop.Slim.S18.FL
import E99Hoop.Slim.S18.Quart
import E99Hoop.Slim.S18.Rules
import E99Hoop.Slim.S18.SideFour

/-!
# The analysis of the level design, joined

S04's statements `SideFourStmt` and `CellLe` (`E99Hoop/Slim/S04/LevelStmt.lean`) without a hypothesis. `rule_two`, `rule_one`, `rule_zero` (`Rules.lean`) and
`flStmt` (`FL.lean`) come with them.
-/

open E99Hoop.Slim.S04

namespace E99Hoop.Slim.S18

theorem sideFour_holds : SideFourStmt := sideFour quartStmt arcStmt

theorem cellLe_holds : CellLe := cellLe flStmt

end E99Hoop.Slim.S18
