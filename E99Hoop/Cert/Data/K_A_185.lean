import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8901 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8901 = true := by decide +kernel
theorem rA8901 : realOK A_f8_3072.par kA 59076837349 1601738 gA8901 mA8901 = true := by decide +kernel
theorem kA8902 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8902 = true := by decide +kernel
theorem rA8902 : realOK A_f8_3072.par kA 59076837349 1601738 gA8902 mA8902 = true := by decide +kernel

end E99Hoop.PairCert
