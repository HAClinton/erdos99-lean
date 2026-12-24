import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8844 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8844 = true := by decide +kernel
theorem rA8844 : realOK A_f8_3072.par kA 59076837349 1601754 gA8844 mA8844 = true := by decide +kernel
theorem kA8845 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8845 = true := by decide +kernel
theorem rA8845 : realOK A_f8_3072.par kA 59076837349 1601754 gA8845 mA8845 = true := by decide +kernel
theorem kA8846 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8846 = true := by decide +kernel
theorem rA8846 : realOK A_f8_3072.par kA 59076837349 1601754 gA8846 mA8846 = true := by decide +kernel
theorem kA8847 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8847 = true := by decide +kernel
theorem rA8847 : realOK A_f8_3072.par kA 59076837349 1601754 gA8847 mA8847 = true := by decide +kernel
theorem kA8848 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8848 = true := by decide +kernel
theorem rA8848 : realOK A_f8_3072.par kA 59076837349 1601754 gA8848 mA8848 = true := by decide +kernel
theorem kA8849 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8849 = true := by decide +kernel
theorem rA8849 : realOK A_f8_3072.par kA 59076837349 1601754 gA8849 mA8849 = true := by decide +kernel
theorem kA8850 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8850 = true := by decide +kernel
theorem rA8850 : realOK A_f8_3072.par kA 59076837349 1601754 gA8850 mA8850 = true := by decide +kernel
theorem kA8851 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8851 = true := by decide +kernel
theorem rA8851 : realOK A_f8_3072.par kA 59076837349 1601754 gA8851 mA8851 = true := by decide +kernel
theorem kA8852 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8852 = true := by decide +kernel
theorem rA8852 : realOK A_f8_3072.par kA 59076837349 1601754 gA8852 mA8852 = true := by decide +kernel

end E99Hoop.PairCert
