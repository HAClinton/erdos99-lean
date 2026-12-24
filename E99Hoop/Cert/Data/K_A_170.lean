import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA197 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA197 = true := by decide +kernel
theorem rA197 : realOK A_f8_3072.par kA 59076837349 2774010 gA197 mA197 = true := by decide +kernel
theorem kA198 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA198 = true := by decide +kernel
theorem rA198 : realOK A_f8_3072.par kA 59076837349 2774010 gA198 mA198 = true := by decide +kernel
theorem kA199 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA199 = true := by decide +kernel
theorem rA199 : realOK A_f8_3072.par kA 59076837349 2774010 gA199 mA199 = true := by decide +kernel
theorem kA200 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA200 = true := by decide +kernel
theorem rA200 : realOK A_f8_3072.par kA 59076837349 2774010 gA200 mA200 = true := by decide +kernel
theorem kA206 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA206 = true := by decide +kernel
theorem rA206 : realOK A_f8_3072.par kA 59076837349 2773878 gA206 mA206 = true := by decide +kernel
theorem kA248 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA248 = true := by decide +kernel
theorem rA248 : realOK A_f8_3072.par kA 59076837349 2772957 gA248 mA248 = true := by decide +kernel
theorem kA256 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA256 = true := by decide +kernel
theorem rA256 : realOK A_f8_3072.par kA 59076837349 2772694 gA256 mA256 = true := by decide +kernel
theorem kA278 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA278 = true := by decide +kernel
theorem rA278 : realOK A_f8_3072.par kA 59076837349 2772169 gA278 mA278 = true := by decide +kernel

end E99Hoop.PairCert
