import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f9_3072
import E99Hoop.Cert.Data.G_A_I00
import E99Hoop.Cert.Data.G_A_I24

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA244 : groupOK A_f9_3072.con A_f9_3072.glob A_f9_3072.circ A_f9_3072.xs gA244 = true := by decide +kernel
theorem rA244 : realOK A_f9_3072.par kA 3748746283 2773220 gA244 mA244 = true := by decide +kernel
theorem kA5657 : groupOK A_f9_3072.con A_f9_3072.glob A_f9_3072.circ A_f9_3072.xs gA5657 = true := by decide +kernel
theorem rA5657 : realOK A_f9_3072.par kA 3748746283 1771788 gA5657 mA5657 = true := by decide +kernel

end E99Hoop.PairCert
