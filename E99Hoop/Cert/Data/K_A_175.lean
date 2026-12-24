import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8631 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8631 = true := by decide +kernel
theorem rA8631 : realOK A_f8_3072.par kA 59076837349 1602404 gA8631 mA8631 = true := by decide +kernel
theorem kA8656 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8656 = true := by decide +kernel
theorem rA8656 : realOK A_f8_3072.par kA 59076837349 1602235 gA8656 mA8656 = true := by decide +kernel
theorem kA8670 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8670 = true := by decide +kernel
theorem rA8670 : realOK A_f8_3072.par kA 59076837349 1602150 gA8670 mA8670 = true := by decide +kernel
theorem kA8687 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8687 = true := by decide +kernel
theorem rA8687 : realOK A_f8_3072.par kA 59076837349 1602066 gA8687 mA8687 = true := by decide +kernel
theorem kA8712 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8712 = true := by decide +kernel
theorem rA8712 : realOK A_f8_3072.par kA 59076837349 1601981 gA8712 mA8712 = true := by decide +kernel
theorem kA8737 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8737 = true := by decide +kernel
theorem rA8737 : realOK A_f8_3072.par kA 59076837349 1601897 gA8737 mA8737 = true := by decide +kernel
theorem kA8758 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8758 = true := by decide +kernel
theorem rA8758 : realOK A_f8_3072.par kA 59076837349 1601854 gA8758 mA8758 = true := by decide +kernel
theorem kA8795 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8795 = true := by decide +kernel
theorem rA8795 : realOK A_f8_3072.par kA 59076837349 1601791 gA8795 mA8795 = true := by decide +kernel
theorem kA8796 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8796 = true := by decide +kernel
theorem rA8796 : realOK A_f8_3072.par kA 59076837349 1601791 gA8796 mA8796 = true := by decide +kernel

end E99Hoop.PairCert
