import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_1536
import E99Hoop.Cert.Data.G_R_F14
import E99Hoop.Cert.Data.G_R_F15
import E99Hoop.Cert.Data.G_R_F16
import E99Hoop.Cert.Data.G_R_F17
import E99Hoop.Cert.Data.G_R_F18
import E99Hoop.Cert.Data.G_R_F21
import E99Hoop.Cert.Data.G_R_I15
import E99Hoop.Cert.Data.G_R_I16
import E99Hoop.Cert.Data.G_R_I17
import E99Hoop.Cert.Data.G_R_I18
import E99Hoop.Cert.Data.G_R_I19
import E99Hoop.Cert.Data.G_R_I20
import E99Hoop.Cert.Data.G_R_I21

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR3878 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3878 = true := by decide +kernel
theorem rR3878 : realOK R_f8_1536.par kR 63605570460 2094334 gR3878 mR3878 = true := by decide +kernel
theorem kR4031 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4031 = true := by decide +kernel
theorem rR4031 : realOK R_f8_1536.par kR 63605570460 2059414 gR4031 mR4031 = true := by decide +kernel
theorem kR4032 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4032 = true := by decide +kernel
theorem rR4032 : realOK R_f8_1536.par kR 63605570460 2059414 gR4032 mR4032 = true := by decide +kernel
theorem kR4108 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4108 = true := by decide +kernel
theorem rR4108 : realOK R_f8_1536.par kR 63605570460 2042409 gR4108 mR4108 = true := by decide +kernel
theorem kR4195 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4195 = true := by decide +kernel
theorem rR4195 : realOK R_f8_1536.par kR 63605570460 2025695 gR4195 mR4195 = true := by decide +kernel
theorem kR4196 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4196 = true := by decide +kernel
theorem rR4196 : realOK R_f8_1536.par kR 63605570460 2025695 gR4196 mR4196 = true := by decide +kernel
theorem kR4280 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4280 = true := by decide +kernel
theorem rR4280 : realOK R_f8_1536.par kR 63605570460 2009261 gR4280 mR4280 = true := by decide +kernel
theorem kR4281 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4281 = true := by decide +kernel
theorem rR4281 : realOK R_f8_1536.par kR 63605570460 2009261 gR4281 mR4281 = true := by decide +kernel
theorem kR4282 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4282 = true := by decide +kernel
theorem rR4282 : realOK R_f8_1536.par kR 63605570460 2009261 gR4282 mR4282 = true := by decide +kernel
theorem kR4375 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4375 = true := by decide +kernel
theorem rR4375 : realOK R_f8_1536.par kR 63605570460 1993099 gR4375 mR4375 = true := by decide +kernel
theorem kR4376 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4376 = true := by decide +kernel
theorem rR4376 : realOK R_f8_1536.par kR 63605570460 1993099 gR4376 mR4376 = true := by decide +kernel
theorem kR4387 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4387 = true := by decide +kernel
theorem rR4387 : realOK R_f8_1536.par kR 63605570460 1985118 gR4387 mR4387 = true := by decide +kernel
theorem kR4464 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4464 = true := by decide +kernel
theorem rR4464 : realOK R_f8_1536.par kR 63605570460 1977201 gR4464 mR4464 = true := by decide +kernel
theorem kR4465 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4465 = true := by decide +kernel
theorem rR4465 : realOK R_f8_1536.par kR 63605570460 1977201 gR4465 mR4465 = true := by decide +kernel
theorem kR4558 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4558 = true := by decide +kernel
theorem rR4558 : realOK R_f8_1536.par kR 63605570460 1961558 gR4558 mR4558 = true := by decide +kernel
theorem kR4559 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4559 = true := by decide +kernel
theorem rR4559 : realOK R_f8_1536.par kR 63605570460 1961558 gR4559 mR4559 = true := by decide +kernel
theorem kR4560 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4560 = true := by decide +kernel
theorem rR4560 : realOK R_f8_1536.par kR 63605570460 1961558 gR4560 mR4560 = true := by decide +kernel
theorem kR4653 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4653 = true := by decide +kernel
theorem rR4653 : realOK R_f8_1536.par kR 63605570460 1946162 gR4653 mR4653 = true := by decide +kernel
theorem kR4654 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4654 = true := by decide +kernel
theorem rR4654 : realOK R_f8_1536.par kR 63605570460 1946162 gR4654 mR4654 = true := by decide +kernel
theorem kR4849 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR4849 = true := by decide +kernel
theorem rR4849 : realOK R_f8_1536.par kR 63605570460 1916082 gR4849 mR4849 = true := by decide +kernel
theorem kR5046 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5046 = true := by decide +kernel
theorem rR5046 : realOK R_f8_1536.par kR 63605570460 1886904 gR5046 mR5046 = true := by decide +kernel
theorem kR5047 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5047 = true := by decide +kernel
theorem rR5047 : realOK R_f8_1536.par kR 63605570460 1886904 gR5047 mR5047 = true := by decide +kernel
theorem kR5143 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5143 = true := by decide +kernel
theorem rR5143 : realOK R_f8_1536.par kR 63605570460 1872636 gR5143 mR5143 = true := by decide +kernel
theorem kR5144 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5144 = true := by decide +kernel
theorem rR5144 : realOK R_f8_1536.par kR 63605570460 1872636 gR5144 mR5144 = true := by decide +kernel
theorem kR5233 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5233 = true := by decide +kernel
theorem rR5233 : realOK R_f8_1536.par kR 63605570460 1858574 gR5233 mR5233 = true := by decide +kernel

end E99Hoop.PairCert
