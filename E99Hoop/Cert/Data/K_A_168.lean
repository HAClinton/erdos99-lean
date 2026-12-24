import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA169 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA169 = true := by decide +kernel
theorem rA169 : realOK A_f8_3072.par kA 59076837349 2774207 gA169 mA169 = true := by decide +kernel
theorem kA170 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA170 = true := by decide +kernel
theorem rA170 : realOK A_f8_3072.par kA 59076837349 2774207 gA170 mA170 = true := by decide +kernel
theorem kA171 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA171 = true := by decide +kernel
theorem rA171 : realOK A_f8_3072.par kA 59076837349 2774207 gA171 mA171 = true := by decide +kernel
theorem kA172 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA172 = true := by decide +kernel
theorem rA172 : realOK A_f8_3072.par kA 59076837349 2774207 gA172 mA172 = true := by decide +kernel
theorem kA173 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA173 = true := by decide +kernel
theorem rA173 : realOK A_f8_3072.par kA 59076837349 2774207 gA173 mA173 = true := by decide +kernel
theorem kA178 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA178 = true := by decide +kernel
theorem rA178 : realOK A_f8_3072.par kA 59076837349 2774141 gA178 mA178 = true := by decide +kernel
theorem kA179 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA179 = true := by decide +kernel
theorem rA179 : realOK A_f8_3072.par kA 59076837349 2774141 gA179 mA179 = true := by decide +kernel
theorem kA180 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA180 = true := by decide +kernel
theorem rA180 : realOK A_f8_3072.par kA 59076837349 2774141 gA180 mA180 = true := by decide +kernel

end E99Hoop.PairCert
