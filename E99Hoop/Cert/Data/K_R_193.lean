import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9899 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9899 = true := by decide +kernel
theorem rR9899 : realOK R_f8_3072.par kR 63605570460 1601791 gR9899 mR9899 = true := by decide +kernel
theorem kR9900 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9900 = true := by decide +kernel
theorem rR9900 : realOK R_f8_3072.par kR 63605570460 1601791 gR9900 mR9900 = true := by decide +kernel
theorem kR9901 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9901 = true := by decide +kernel
theorem rR9901 : realOK R_f8_3072.par kR 63605570460 1601791 gR9901 mR9901 = true := by decide +kernel
theorem kR9902 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9902 = true := by decide +kernel
theorem rR9902 : realOK R_f8_3072.par kR 63605570460 1601791 gR9902 mR9902 = true := by decide +kernel
theorem kR9903 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9903 = true := by decide +kernel
theorem rR9903 : realOK R_f8_3072.par kR 63605570460 1601781 gR9903 mR9903 = true := by decide +kernel
theorem kR9904 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9904 = true := by decide +kernel
theorem rR9904 : realOK R_f8_3072.par kR 63605570460 1601781 gR9904 mR9904 = true := by decide +kernel
theorem kR9905 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9905 = true := by decide +kernel
theorem rR9905 : realOK R_f8_3072.par kR 63605570460 1601781 gR9905 mR9905 = true := by decide +kernel
theorem kR9906 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9906 = true := by decide +kernel
theorem rR9906 : realOK R_f8_3072.par kR 63605570460 1601781 gR9906 mR9906 = true := by decide +kernel
theorem kR9907 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9907 = true := by decide +kernel
theorem rR9907 : realOK R_f8_3072.par kR 63605570460 1601781 gR9907 mR9907 = true := by decide +kernel

end E99Hoop.PairCert
