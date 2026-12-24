import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_F21
import E99Hoop.Cert.Data.G_R_F27
import E99Hoop.Cert.Data.G_R_I20
import E99Hoop.Cert.Data.G_R_I23
import E99Hoop.Cert.Data.G_R_I25
import E99Hoop.Cert.Data.G_R_I26
import E99Hoop.Cert.Data.G_R_I28
import E99Hoop.Cert.Data.G_R_I30

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR5048 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR5048 = true := by decide +kernel
theorem rR5048 : realOK R_f8_3072.par kR 63605570460 1886904 gR5048 mR5048 = true := by decide +kernel
theorem kR5145 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR5145 = true := by decide +kernel
theorem rR5145 : realOK R_f8_3072.par kR 63605570460 1872636 gR5145 mR5145 = true := by decide +kernel
theorem kR5655 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR5655 = true := by decide +kernel
theorem rR5655 : realOK R_f8_3072.par kR 63605570460 1804266 gR5655 mR5655 = true := by decide +kernel
theorem kR6102 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR6102 = true := by decide +kernel
theorem rR6102 : realOK R_f8_3072.par kR 63605570460 1759091 gR6102 mR6102 = true := by decide +kernel
theorem kR6103 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR6103 = true := by decide +kernel
theorem rR6103 : realOK R_f8_3072.par kR 63605570460 1759091 gR6103 mR6103 = true := by decide +kernel
theorem kR6299 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR6299 = true := by decide +kernel
theorem rR6299 : realOK R_f8_3072.par kR 63605570460 1746554 gR6299 mR6299 = true := by decide +kernel
theorem kR6675 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR6675 = true := by decide +kernel
theorem rR6675 : realOK R_f8_3072.par kR 63605570460 1721944 gR6675 mR6675 = true := by decide +kernel
theorem kR6685 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR6685 = true := by decide +kernel
theorem rR6685 : realOK R_f8_3072.par kR 63605570460 1718910 gR6685 mR6685 = true := by decide +kernel
theorem kR6778 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR6778 = true := by decide +kernel
theorem rR6778 : realOK R_f8_3072.par kR 63605570460 1715885 gR6778 mR6778 = true := by decide +kernel
theorem kR7353 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR7353 = true := by decide +kernel
theorem rR7353 : realOK R_f8_3072.par kR 63605570460 1674465 gR7353 mR7353 = true := by decide +kernel
theorem kR7354 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR7354 = true := by decide +kernel
theorem rR7354 : realOK R_f8_3072.par kR 63605570460 1674465 gR7354 mR7354 = true := by decide +kernel
theorem kR7355 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR7355 = true := by decide +kernel
theorem rR7355 : realOK R_f8_3072.par kR 63605570460 1674465 gR7355 mR7355 = true := by decide +kernel
theorem kR8284 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR8284 = true := by decide +kernel
theorem rR8284 : realOK R_f8_3072.par kR 63605570460 1640257 gR8284 mR8284 = true := by decide +kernel

end E99Hoop.PairCert
