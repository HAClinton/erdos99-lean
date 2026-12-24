import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_F00
import E99Hoop.Cert.Data.G_R_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR183 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR183 = true := by decide +kernel
theorem rR183 : realOK R_f8_3072.par kR 63605570460 2774273 gR183 mR183 = true := by decide +kernel
theorem kR184 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR184 = true := by decide +kernel
theorem rR184 : realOK R_f8_3072.par kR 63605570460 2774273 gR184 mR184 = true := by decide +kernel
theorem kR185 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR185 = true := by decide +kernel
theorem rR185 : realOK R_f8_3072.par kR 63605570460 2774273 gR185 mR185 = true := by decide +kernel
theorem kR186 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR186 = true := by decide +kernel
theorem rR186 : realOK R_f8_3072.par kR 63605570460 2774273 gR186 mR186 = true := by decide +kernel
theorem kR187 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR187 = true := by decide +kernel
theorem rR187 : realOK R_f8_3072.par kR 63605570460 2774273 gR187 mR187 = true := by decide +kernel
theorem kR188 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR188 = true := by decide +kernel
theorem rR188 : realOK R_f8_3072.par kR 63605570460 2774273 gR188 mR188 = true := by decide +kernel
theorem kR189 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR189 = true := by decide +kernel
theorem rR189 : realOK R_f8_3072.par kR 63605570460 2774273 gR189 mR189 = true := by decide +kernel
theorem kR192 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR192 = true := by decide +kernel
theorem rR192 : realOK R_f8_3072.par kR 63605570460 2773746 gR192 mR192 = true := by decide +kernel
theorem kR193 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR193 = true := by decide +kernel
theorem rR193 : realOK R_f8_3072.par kR 63605570460 2773746 gR193 mR193 = true := by decide +kernel
theorem kR194 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR194 = true := by decide +kernel
theorem rR194 : realOK R_f8_3072.par kR 63605570460 2773746 gR194 mR194 = true := by decide +kernel

end E99Hoop.PairCert
