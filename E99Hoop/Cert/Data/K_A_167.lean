import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_F00
import E99Hoop.Cert.Data.G_A_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA158 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA158 = true := by decide +kernel
theorem rA158 : realOK A_f8_3072.par kA 59076837349 2774273 gA158 mA158 = true := by decide +kernel
theorem kA159 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA159 = true := by decide +kernel
theorem rA159 : realOK A_f8_3072.par kA 59076837349 2774273 gA159 mA159 = true := by decide +kernel
theorem kA160 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA160 = true := by decide +kernel
theorem rA160 : realOK A_f8_3072.par kA 59076837349 2774273 gA160 mA160 = true := by decide +kernel
theorem kA161 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA161 = true := by decide +kernel
theorem rA161 : realOK A_f8_3072.par kA 59076837349 2774273 gA161 mA161 = true := by decide +kernel
theorem kA162 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA162 = true := by decide +kernel
theorem rA162 : realOK A_f8_3072.par kA 59076837349 2774273 gA162 mA162 = true := by decide +kernel
theorem kA163 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA163 = true := by decide +kernel
theorem rA163 : realOK A_f8_3072.par kA 59076837349 2774273 gA163 mA163 = true := by decide +kernel
theorem kA164 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA164 = true := by decide +kernel
theorem rA164 : realOK A_f8_3072.par kA 59076837349 2774273 gA164 mA164 = true := by decide +kernel
theorem kA165 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA165 = true := by decide +kernel
theorem rA165 : realOK A_f8_3072.par kA 59076837349 2774273 gA165 mA165 = true := by decide +kernel
theorem kA166 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA166 = true := by decide +kernel
theorem rA166 : realOK A_f8_3072.par kA 59076837349 2774273 gA166 mA166 = true := by decide +kernel
theorem kA168 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA168 = true := by decide +kernel
theorem rA168 : realOK A_f8_3072.par kA 59076837349 2774207 gA168 mA168 = true := by decide +kernel

end E99Hoop.PairCert
