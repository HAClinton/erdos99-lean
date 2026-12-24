import E99Hoop.Cert.CircKernel
import E99Hoop.Cert.Data.L_A_f9_3072

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert.A_f9_3072

theorem circ_p18 : circOK par cwA circ 144 8 = true := by decide +kernel
theorem circ_p19 : circOK par cwA circ 152 8 = true := by decide +kernel
theorem circ_p20 : circOK par cwA circ 160 8 = true := by decide +kernel
theorem circ_p21 : circOK par cwA circ 168 8 = true := by decide +kernel
theorem circ_p22 : circOK par cwA circ 176 8 = true := by decide +kernel
theorem circ_p23 : circOK par cwA circ 184 8 = true := by decide +kernel

end E99Hoop.PairCert.A_f9_3072
