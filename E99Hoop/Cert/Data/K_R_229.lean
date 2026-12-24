import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f9_6144
import E99Hoop.Cert.Data.G_R_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR554 : groupOK R_f9_6144.con R_f9_6144.glob R_f9_6144.circ R_f9_6144.xs gR554 = true := by decide +kernel
theorem rR554 : realOK R_f9_6144.par kR 4031792102 2757545 gR554 mR554 = true := by decide +kernel

end E99Hoop.PairCert
