import E99Hoop.Cert.CircKernel
import E99Hoop.Cert.Data.L_R_f9_3072

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert.R_f9_3072

theorem circ_p6 : circOK par cwR circ 48 8 = true := by decide +kernel
theorem circ_p7 : circOK par cwR circ 56 8 = true := by decide +kernel
theorem circ_p8 : circOK par cwR circ 64 8 = true := by decide +kernel
theorem circ_p9 : circOK par cwR circ 72 8 = true := by decide +kernel
theorem circ_p10 : circOK par cwR circ 80 8 = true := by decide +kernel
theorem circ_p11 : circOK par cwR circ 88 8 = true := by decide +kernel

end E99Hoop.PairCert.R_f9_3072
