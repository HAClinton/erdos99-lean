import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8882 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8882 = true := by decide +kernel
theorem rA8882 : realOK A_f8_3072.par kA 59076837349 1601744 gA8882 mA8882 = true := by decide +kernel
theorem kA8883 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8883 = true := by decide +kernel
theorem rA8883 : realOK A_f8_3072.par kA 59076837349 1601744 gA8883 mA8883 = true := by decide +kernel
theorem kA8885 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8885 = true := by decide +kernel
theorem rA8885 : realOK A_f8_3072.par kA 59076837349 1601741 gA8885 mA8885 = true := by decide +kernel
theorem kA8886 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8886 = true := by decide +kernel
theorem rA8886 : realOK A_f8_3072.par kA 59076837349 1601741 gA8886 mA8886 = true := by decide +kernel
theorem kA8887 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8887 = true := by decide +kernel
theorem rA8887 : realOK A_f8_3072.par kA 59076837349 1601741 gA8887 mA8887 = true := by decide +kernel
theorem kA8888 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8888 = true := by decide +kernel
theorem rA8888 : realOK A_f8_3072.par kA 59076837349 1601741 gA8888 mA8888 = true := by decide +kernel
theorem kA8889 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8889 = true := by decide +kernel
theorem rA8889 : realOK A_f8_3072.par kA 59076837349 1601741 gA8889 mA8889 = true := by decide +kernel
theorem kA8890 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8890 = true := by decide +kernel
theorem rA8890 : realOK A_f8_3072.par kA 59076837349 1601741 gA8890 mA8890 = true := by decide +kernel
theorem kA8891 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8891 = true := by decide +kernel
theorem rA8891 : realOK A_f8_3072.par kA 59076837349 1601741 gA8891 mA8891 = true := by decide +kernel

end E99Hoop.PairCert
