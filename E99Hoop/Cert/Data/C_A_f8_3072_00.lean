import E99Hoop.Cert.CircKernel
import E99Hoop.Cert.Data.L_A_f8_3072

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert.A_f8_3072

theorem circ_shape : circShape par cwA circ = true := by decide +kernel
theorem circ_p0 : circOK par cwA circ 0 8 = true := by decide +kernel
theorem circ_p1 : circOK par cwA circ 8 8 = true := by decide +kernel
theorem circ_p2 : circOK par cwA circ 16 8 = true := by decide +kernel
theorem circ_p3 : circOK par cwA circ 24 8 = true := by decide +kernel
theorem circ_p4 : circOK par cwA circ 32 8 = true := by decide +kernel
theorem circ_p5 : circOK par cwA circ 40 8 = true := by decide +kernel

end E99Hoop.PairCert.A_f8_3072
