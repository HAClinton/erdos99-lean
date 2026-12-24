import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9917 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9917 = true := by decide +kernel
theorem rR9917 : realOK R_f8_3072.par kR 63605570460 1601770 gR9917 mR9917 = true := by decide +kernel
theorem kR9918 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9918 = true := by decide +kernel
theorem rR9918 : realOK R_f8_3072.par kR 63605570460 1601770 gR9918 mR9918 = true := by decide +kernel
theorem kR9919 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9919 = true := by decide +kernel
theorem rR9919 : realOK R_f8_3072.par kR 63605570460 1601770 gR9919 mR9919 = true := by decide +kernel
theorem kR9920 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9920 = true := by decide +kernel
theorem rR9920 : realOK R_f8_3072.par kR 63605570460 1601770 gR9920 mR9920 = true := by decide +kernel
theorem kR9921 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9921 = true := by decide +kernel
theorem rR9921 : realOK R_f8_3072.par kR 63605570460 1601770 gR9921 mR9921 = true := by decide +kernel

end E99Hoop.PairCert
