import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8820 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8820 = true := by decide +kernel
theorem rA8820 : realOK A_f8_3072.par kA 59076837349 1601770 gA8820 mA8820 = true := by decide +kernel
theorem kA8821 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8821 = true := by decide +kernel
theorem rA8821 : realOK A_f8_3072.par kA 59076837349 1601770 gA8821 mA8821 = true := by decide +kernel
theorem kA8827 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8827 = true := by decide +kernel
theorem rA8827 : realOK A_f8_3072.par kA 59076837349 1601765 gA8827 mA8827 = true := by decide +kernel
theorem kA8828 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8828 = true := by decide +kernel
theorem rA8828 : realOK A_f8_3072.par kA 59076837349 1601765 gA8828 mA8828 = true := by decide +kernel
theorem kA8829 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8829 = true := by decide +kernel
theorem rA8829 : realOK A_f8_3072.par kA 59076837349 1601759 gA8829 mA8829 = true := by decide +kernel
theorem kA8830 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8830 = true := by decide +kernel
theorem rA8830 : realOK A_f8_3072.par kA 59076837349 1601759 gA8830 mA8830 = true := by decide +kernel
theorem kA8831 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8831 = true := by decide +kernel
theorem rA8831 : realOK A_f8_3072.par kA 59076837349 1601759 gA8831 mA8831 = true := by decide +kernel
theorem kA8832 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8832 = true := by decide +kernel
theorem rA8832 : realOK A_f8_3072.par kA 59076837349 1601759 gA8832 mA8832 = true := by decide +kernel
theorem kA8833 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8833 = true := by decide +kernel
theorem rA8833 : realOK A_f8_3072.par kA 59076837349 1601759 gA8833 mA8833 = true := by decide +kernel

end E99Hoop.PairCert
