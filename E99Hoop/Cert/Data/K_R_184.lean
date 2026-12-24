import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_1536
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9886 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR9886 = true := by decide +kernel
theorem rR9886 : realOK R_f8_1536.par kR 63605570460 1601802 gR9886 mR9886 = true := by decide +kernel
theorem kR9887 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR9887 = true := by decide +kernel
theorem rR9887 : realOK R_f8_1536.par kR 63605570460 1601802 gR9887 mR9887 = true := by decide +kernel
theorem kR9888 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR9888 = true := by decide +kernel
theorem rR9888 : realOK R_f8_1536.par kR 63605570460 1601802 gR9888 mR9888 = true := by decide +kernel

end E99Hoop.PairCert
