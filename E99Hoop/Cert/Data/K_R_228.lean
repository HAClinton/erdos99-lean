import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f9_3072
import E99Hoop.Cert.Data.G_R_F01
import E99Hoop.Cert.Data.G_R_I30
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR1104 : groupOK R_f9_3072.con R_f9_3072.glob R_f9_3072.circ R_f9_3072.xs gR1104 = true := by decide +kernel
theorem rR1104 : realOK R_f9_3072.par kR 4031792102 2708761 gR1104 mR1104 = true := by decide +kernel
theorem kR8289 : groupOK R_f9_3072.con R_f9_3072.glob R_f9_3072.circ R_f9_3072.xs gR8289 = true := by decide +kernel
theorem rR8289 : realOK R_f9_3072.par kR 4031792102 1640257 gR8289 mR8289 = true := by decide +kernel
theorem kR8290 : groupOK R_f9_3072.con R_f9_3072.glob R_f9_3072.circ R_f9_3072.xs gR8290 = true := by decide +kernel
theorem rR8290 : realOK R_f9_3072.par kR 4031792102 1640257 gR8290 mR8290 = true := by decide +kernel
theorem kR9029 : groupOK R_f9_3072.con R_f9_3072.glob R_f9_3072.circ R_f9_3072.xs gR9029 = true := by decide +kernel
theorem rR9029 : realOK R_f9_3072.par kR 4031792102 1616695 gR9029 mR9029 = true := by decide +kernel
theorem kR9703 : groupOK R_f9_3072.con R_f9_3072.glob R_f9_3072.circ R_f9_3072.xs gR9703 = true := by decide +kernel
theorem rR9703 : realOK R_f9_3072.par kR 4031792102 1603080 gR9703 mR9703 = true := by decide +kernel

end E99Hoop.PairCert
