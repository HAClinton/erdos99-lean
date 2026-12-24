import E99Hoop.Cert.CircKernel
import E99Hoop.Cert.Data.L_R_f9_3072

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert.R_f9_3072

theorem circ_p12 : circOK par cwR circ 96 8 = true := by decide +kernel
theorem circ_p13 : circOK par cwR circ 104 8 = true := by decide +kernel
theorem circ_p14 : circOK par cwR circ 112 8 = true := by decide +kernel
theorem circ_p15 : circOK par cwR circ 120 8 = true := by decide +kernel
theorem circ_p16 : circOK par cwR circ 128 8 = true := by decide +kernel
theorem circ_p17 : circOK par cwR circ 136 8 = true := by decide +kernel

end E99Hoop.PairCert.R_f9_3072
