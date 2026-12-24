import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9700 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9700 = true := by decide +kernel
theorem rR9700 : realOK R_f8_3072.par kR 63605570460 1603080 gR9700 mR9700 = true := by decide +kernel
theorem kR9701 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9701 = true := by decide +kernel
theorem rR9701 : realOK R_f8_3072.par kR 63605570460 1603080 gR9701 mR9701 = true := by decide +kernel
theorem kR9702 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9702 = true := by decide +kernel
theorem rR9702 : realOK R_f8_3072.par kR 63605570460 1603080 gR9702 mR9702 = true := by decide +kernel
theorem kR9727 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9727 = true := by decide +kernel
theorem rR9727 : realOK R_f8_3072.par kR 63605570460 1602742 gR9727 mR9727 = true := by decide +kernel
theorem kR9728 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9728 = true := by decide +kernel
theorem rR9728 : realOK R_f8_3072.par kR 63605570460 1602742 gR9728 mR9728 = true := by decide +kernel
theorem kR9749 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9749 = true := by decide +kernel
theorem rR9749 : realOK R_f8_3072.par kR 63605570460 1602404 gR9749 mR9749 = true := by decide +kernel
theorem kR9750 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9750 = true := by decide +kernel
theorem rR9750 : realOK R_f8_3072.par kR 63605570460 1602404 gR9750 mR9750 = true := by decide +kernel
theorem kR9751 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9751 = true := by decide +kernel
theorem rR9751 : realOK R_f8_3072.par kR 63605570460 1602404 gR9751 mR9751 = true := by decide +kernel
theorem kR9752 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9752 = true := by decide +kernel
theorem rR9752 : realOK R_f8_3072.par kR 63605570460 1602404 gR9752 mR9752 = true := by decide +kernel
theorem kR9753 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9753 = true := by decide +kernel
theorem rR9753 : realOK R_f8_3072.par kR 63605570460 1602404 gR9753 mR9753 = true := by decide +kernel

end E99Hoop.PairCert
