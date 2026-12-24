import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I00
import E99Hoop.Cert.Data.G_R_I01
import E99Hoop.Cert.Data.G_R_I04
import E99Hoop.Cert.Data.G_R_I05

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR195 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR195 = true := by decide +kernel
theorem rR195 : realOK R_f8_3072.par kR 63605570460 2773746 gR195 mR195 = true := by decide +kernel
theorem kR208 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR208 = true := by decide +kernel
theorem rR208 : realOK R_f8_3072.par kR 63605570460 2773220 gR208 mR208 = true := by decide +kernel
theorem kR229 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR229 = true := by decide +kernel
theorem rR229 : realOK R_f8_3072.par kR 63605570460 2772169 gR229 mR229 = true := by decide +kernel
theorem kR551 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR551 = true := by decide +kernel
theorem rR551 : realOK R_f8_3072.par kR 63605570460 2757545 gR551 mR551 = true := by decide +kernel
theorem kR552 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR552 = true := by decide +kernel
theorem rR552 : realOK R_f8_3072.par kR 63605570460 2757545 gR552 mR552 = true := by decide +kernel
theorem kR553 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR553 = true := by decide +kernel
theorem rR553 : realOK R_f8_3072.par kR 63605570460 2757545 gR553 mR553 = true := by decide +kernel
theorem kR639 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR639 = true := by decide +kernel
theorem rR639 : realOK R_f8_3072.par kR 63605570460 2749270 gR639 mR639 = true := by decide +kernel
theorem kR975 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR975 = true := by decide +kernel
theorem rR975 : realOK R_f8_3072.par kR 63605570460 2712749 gR975 mR975 = true := by decide +kernel
theorem kR1346 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR1346 = true := by decide +kernel
theorem rR1346 : realOK R_f8_3072.par kR 63605570460 2677353 gR1346 mR1346 = true := by decide +kernel
theorem kR2092 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR2092 = true := by decide +kernel
theorem rR2092 : realOK R_f8_3072.par kR 63605570460 2518758 gR2092 mR2092 = true := by decide +kernel
theorem kR2451 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR2451 = true := by decide +kernel
theorem rR2451 : realOK R_f8_3072.par kR 63605570460 2453628 gR2451 mR2451 = true := by decide +kernel

end E99Hoop.PairCert
