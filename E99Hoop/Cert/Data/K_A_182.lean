import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8873 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8873 = true := by decide +kernel
theorem rA8873 : realOK A_f8_3072.par kA 59076837349 1601744 gA8873 mA8873 = true := by decide +kernel
theorem kA8874 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8874 = true := by decide +kernel
theorem rA8874 : realOK A_f8_3072.par kA 59076837349 1601744 gA8874 mA8874 = true := by decide +kernel
theorem kA8875 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8875 = true := by decide +kernel
theorem rA8875 : realOK A_f8_3072.par kA 59076837349 1601744 gA8875 mA8875 = true := by decide +kernel
theorem kA8876 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8876 = true := by decide +kernel
theorem rA8876 : realOK A_f8_3072.par kA 59076837349 1601744 gA8876 mA8876 = true := by decide +kernel
theorem kA8877 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8877 = true := by decide +kernel
theorem rA8877 : realOK A_f8_3072.par kA 59076837349 1601744 gA8877 mA8877 = true := by decide +kernel
theorem kA8878 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8878 = true := by decide +kernel
theorem rA8878 : realOK A_f8_3072.par kA 59076837349 1601744 gA8878 mA8878 = true := by decide +kernel
theorem kA8879 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8879 = true := by decide +kernel
theorem rA8879 : realOK A_f8_3072.par kA 59076837349 1601744 gA8879 mA8879 = true := by decide +kernel
theorem kA8880 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8880 = true := by decide +kernel
theorem rA8880 : realOK A_f8_3072.par kA 59076837349 1601744 gA8880 mA8880 = true := by decide +kernel
theorem kA8881 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8881 = true := by decide +kernel
theorem rA8881 : realOK A_f8_3072.par kA 59076837349 1601744 gA8881 mA8881 = true := by decide +kernel

end E99Hoop.PairCert
