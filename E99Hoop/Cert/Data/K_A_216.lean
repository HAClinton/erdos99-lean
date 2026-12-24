import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f9_6144
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8822 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8822 = true := by decide +kernel
theorem rA8822 : realOK A_f9_6144.par kA 3748746283 1601770 gA8822 mA8822 = true := by decide +kernel
theorem kA8842 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8842 = true := by decide +kernel
theorem rA8842 : realOK A_f9_6144.par kA 3748746283 1601759 gA8842 mA8842 = true := by decide +kernel
theorem kA8864 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8864 = true := by decide +kernel
theorem rA8864 : realOK A_f9_6144.par kA 3748746283 1601749 gA8864 mA8864 = true := by decide +kernel
theorem kA8884 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8884 = true := by decide +kernel
theorem rA8884 : realOK A_f9_6144.par kA 3748746283 1601744 gA8884 mA8884 = true := by decide +kernel

end E99Hoop.PairCert
