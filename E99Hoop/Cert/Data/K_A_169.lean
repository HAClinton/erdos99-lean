import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA181 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA181 = true := by decide +kernel
theorem rA181 : realOK A_f8_3072.par kA 59076837349 2774141 gA181 mA181 = true := by decide +kernel
theorem kA182 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA182 = true := by decide +kernel
theorem rA182 : realOK A_f8_3072.par kA 59076837349 2774141 gA182 mA182 = true := by decide +kernel
theorem kA183 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA183 = true := by decide +kernel
theorem rA183 : realOK A_f8_3072.par kA 59076837349 2774141 gA183 mA183 = true := by decide +kernel
theorem kA184 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA184 = true := by decide +kernel
theorem rA184 : realOK A_f8_3072.par kA 59076837349 2774141 gA184 mA184 = true := by decide +kernel
theorem kA185 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA185 = true := by decide +kernel
theorem rA185 : realOK A_f8_3072.par kA 59076837349 2774141 gA185 mA185 = true := by decide +kernel
theorem kA186 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA186 = true := by decide +kernel
theorem rA186 : realOK A_f8_3072.par kA 59076837349 2774141 gA186 mA186 = true := by decide +kernel
theorem kA195 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA195 = true := by decide +kernel
theorem rA195 : realOK A_f8_3072.par kA 59076837349 2774010 gA195 mA195 = true := by decide +kernel
theorem kA196 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA196 = true := by decide +kernel
theorem rA196 : realOK A_f8_3072.par kA 59076837349 2774010 gA196 mA196 = true := by decide +kernel

end E99Hoop.PairCert
