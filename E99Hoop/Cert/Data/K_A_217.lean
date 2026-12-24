import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f9_6144
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8903 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8903 = true := by decide +kernel
theorem rA8903 : realOK A_f9_6144.par kA 3748746283 1601738 gA8903 mA8903 = true := by decide +kernel

end E99Hoop.PairCert
