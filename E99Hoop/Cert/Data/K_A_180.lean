import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8853 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8853 = true := by decide +kernel
theorem rA8853 : realOK A_f8_3072.par kA 59076837349 1601749 gA8853 mA8853 = true := by decide +kernel
theorem kA8854 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8854 = true := by decide +kernel
theorem rA8854 : realOK A_f8_3072.par kA 59076837349 1601749 gA8854 mA8854 = true := by decide +kernel
theorem kA8855 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8855 = true := by decide +kernel
theorem rA8855 : realOK A_f8_3072.par kA 59076837349 1601749 gA8855 mA8855 = true := by decide +kernel
theorem kA8856 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8856 = true := by decide +kernel
theorem rA8856 : realOK A_f8_3072.par kA 59076837349 1601749 gA8856 mA8856 = true := by decide +kernel
theorem kA8857 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8857 = true := by decide +kernel
theorem rA8857 : realOK A_f8_3072.par kA 59076837349 1601749 gA8857 mA8857 = true := by decide +kernel
theorem kA8858 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8858 = true := by decide +kernel
theorem rA8858 : realOK A_f8_3072.par kA 59076837349 1601749 gA8858 mA8858 = true := by decide +kernel
theorem kA8859 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8859 = true := by decide +kernel
theorem rA8859 : realOK A_f8_3072.par kA 59076837349 1601749 gA8859 mA8859 = true := by decide +kernel
theorem kA8860 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8860 = true := by decide +kernel
theorem rA8860 : realOK A_f8_3072.par kA 59076837349 1601749 gA8860 mA8860 = true := by decide +kernel
theorem kA8861 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8861 = true := by decide +kernel
theorem rA8861 : realOK A_f8_3072.par kA 59076837349 1601749 gA8861 mA8861 = true := by decide +kernel
theorem kA8862 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8862 = true := by decide +kernel
theorem rA8862 : realOK A_f8_3072.par kA 59076837349 1601749 gA8862 mA8862 = true := by decide +kernel

end E99Hoop.PairCert
