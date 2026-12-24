import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8892 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8892 = true := by decide +kernel
theorem rA8892 : realOK A_f8_3072.par kA 59076837349 1601741 gA8892 mA8892 = true := by decide +kernel
theorem kA8893 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8893 = true := by decide +kernel
theorem rA8893 : realOK A_f8_3072.par kA 59076837349 1601741 gA8893 mA8893 = true := by decide +kernel
theorem kA8894 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8894 = true := by decide +kernel
theorem rA8894 : realOK A_f8_3072.par kA 59076837349 1601741 gA8894 mA8894 = true := by decide +kernel
theorem kA8895 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8895 = true := by decide +kernel
theorem rA8895 : realOK A_f8_3072.par kA 59076837349 1601738 gA8895 mA8895 = true := by decide +kernel
theorem kA8896 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8896 = true := by decide +kernel
theorem rA8896 : realOK A_f8_3072.par kA 59076837349 1601738 gA8896 mA8896 = true := by decide +kernel
theorem kA8897 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8897 = true := by decide +kernel
theorem rA8897 : realOK A_f8_3072.par kA 59076837349 1601738 gA8897 mA8897 = true := by decide +kernel
theorem kA8898 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8898 = true := by decide +kernel
theorem rA8898 : realOK A_f8_3072.par kA 59076837349 1601738 gA8898 mA8898 = true := by decide +kernel
theorem kA8899 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8899 = true := by decide +kernel
theorem rA8899 : realOK A_f8_3072.par kA 59076837349 1601738 gA8899 mA8899 = true := by decide +kernel
theorem kA8900 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8900 = true := by decide +kernel
theorem rA8900 : realOK A_f8_3072.par kA 59076837349 1601738 gA8900 mA8900 = true := by decide +kernel

end E99Hoop.PairCert
