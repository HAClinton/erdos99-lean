import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9838 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9838 = true := by decide +kernel
theorem rR9838 : realOK R_f8_3072.par kR 63605570460 1601897 gR9838 mR9838 = true := by decide +kernel
theorem kR9839 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9839 = true := by decide +kernel
theorem rR9839 : realOK R_f8_3072.par kR 63605570460 1601897 gR9839 mR9839 = true := by decide +kernel
theorem kR9840 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9840 = true := by decide +kernel
theorem rR9840 : realOK R_f8_3072.par kR 63605570460 1601897 gR9840 mR9840 = true := by decide +kernel
theorem kR9860 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9860 = true := by decide +kernel
theorem rR9860 : realOK R_f8_3072.par kR 63605570460 1601854 gR9860 mR9860 = true := by decide +kernel
theorem kR9879 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9879 = true := by decide +kernel
theorem rR9879 : realOK R_f8_3072.par kR 63605570460 1601812 gR9879 mR9879 = true := by decide +kernel
theorem kR9880 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9880 = true := by decide +kernel
theorem rR9880 : realOK R_f8_3072.par kR 63605570460 1601812 gR9880 mR9880 = true := by decide +kernel
theorem kR9881 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9881 = true := by decide +kernel
theorem rR9881 : realOK R_f8_3072.par kR 63605570460 1601812 gR9881 mR9881 = true := by decide +kernel
theorem kR9882 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9882 = true := by decide +kernel
theorem rR9882 : realOK R_f8_3072.par kR 63605570460 1601812 gR9882 mR9882 = true := by decide +kernel
theorem kR9889 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9889 = true := by decide +kernel
theorem rR9889 : realOK R_f8_3072.par kR 63605570460 1601791 gR9889 mR9889 = true := by decide +kernel

end E99Hoop.PairCert
