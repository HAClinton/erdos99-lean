import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8559 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8559 = true := by decide +kernel
theorem rA8559 : realOK A_f8_3072.par kA 59076837349 1603080 gA8559 mA8559 = true := by decide +kernel
theorem kA8571 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8571 = true := by decide +kernel
theorem rA8571 : realOK A_f8_3072.par kA 59076837349 1602911 gA8571 mA8571 = true := by decide +kernel
theorem kA8590 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8590 = true := by decide +kernel
theorem rA8590 : realOK A_f8_3072.par kA 59076837349 1602742 gA8590 mA8590 = true := by decide +kernel
theorem kA8591 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8591 = true := by decide +kernel
theorem rA8591 : realOK A_f8_3072.par kA 59076837349 1602742 gA8591 mA8591 = true := by decide +kernel
theorem kA8592 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8592 = true := by decide +kernel
theorem rA8592 : realOK A_f8_3072.par kA 59076837349 1602742 gA8592 mA8592 = true := by decide +kernel
theorem kA8593 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8593 = true := by decide +kernel
theorem rA8593 : realOK A_f8_3072.par kA 59076837349 1602742 gA8593 mA8593 = true := by decide +kernel
theorem kA8611 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8611 = true := by decide +kernel
theorem rA8611 : realOK A_f8_3072.par kA 59076837349 1602573 gA8611 mA8611 = true := by decide +kernel
theorem kA8629 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8629 = true := by decide +kernel
theorem rA8629 : realOK A_f8_3072.par kA 59076837349 1602404 gA8629 mA8629 = true := by decide +kernel
theorem kA8630 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8630 = true := by decide +kernel
theorem rA8630 : realOK A_f8_3072.par kA 59076837349 1602404 gA8630 mA8630 = true := by decide +kernel

end E99Hoop.PairCert
