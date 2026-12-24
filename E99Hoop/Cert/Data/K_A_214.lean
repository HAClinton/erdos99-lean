import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f9_6144
import E99Hoop.Cert.Data.G_A_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA174 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA174 = true := by decide +kernel
theorem rA174 : realOK A_f9_6144.par kA 3748746283 2774207 gA174 mA174 = true := by decide +kernel
theorem kA187 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA187 = true := by decide +kernel
theorem rA187 : realOK A_f9_6144.par kA 3748746283 2774141 gA187 mA187 = true := by decide +kernel
theorem kA201 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA201 = true := by decide +kernel
theorem rA201 : realOK A_f9_6144.par kA 3748746283 2774010 gA201 mA201 = true := by decide +kernel
theorem kA207 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA207 = true := by decide +kernel
theorem rA207 : realOK A_f9_6144.par kA 3748746283 2773878 gA207 mA207 = true := by decide +kernel

end E99Hoop.PairCert
