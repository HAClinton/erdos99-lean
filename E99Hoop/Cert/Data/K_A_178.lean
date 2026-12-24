import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8834 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8834 = true := by decide +kernel
theorem rA8834 : realOK A_f8_3072.par kA 59076837349 1601759 gA8834 mA8834 = true := by decide +kernel
theorem kA8835 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8835 = true := by decide +kernel
theorem rA8835 : realOK A_f8_3072.par kA 59076837349 1601759 gA8835 mA8835 = true := by decide +kernel
theorem kA8836 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8836 = true := by decide +kernel
theorem rA8836 : realOK A_f8_3072.par kA 59076837349 1601759 gA8836 mA8836 = true := by decide +kernel
theorem kA8837 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8837 = true := by decide +kernel
theorem rA8837 : realOK A_f8_3072.par kA 59076837349 1601759 gA8837 mA8837 = true := by decide +kernel
theorem kA8838 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8838 = true := by decide +kernel
theorem rA8838 : realOK A_f8_3072.par kA 59076837349 1601759 gA8838 mA8838 = true := by decide +kernel
theorem kA8839 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8839 = true := by decide +kernel
theorem rA8839 : realOK A_f8_3072.par kA 59076837349 1601759 gA8839 mA8839 = true := by decide +kernel
theorem kA8840 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8840 = true := by decide +kernel
theorem rA8840 : realOK A_f8_3072.par kA 59076837349 1601759 gA8840 mA8840 = true := by decide +kernel
theorem kA8841 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8841 = true := by decide +kernel
theorem rA8841 : realOK A_f8_3072.par kA 59076837349 1601759 gA8841 mA8841 = true := by decide +kernel
theorem kA8843 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8843 = true := by decide +kernel
theorem rA8843 : realOK A_f8_3072.par kA 59076837349 1601754 gA8843 mA8843 = true := by decide +kernel

end E99Hoop.PairCert
