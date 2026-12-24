import E99Hoop.Cert.SmallKernel
import E99Hoop.Cert.Data.L_A_f8_3072

/-! The small tables of the layout A_f8_3072: helper I's kernel check. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert.A_f8_3072

theorem small_ok : smallOK par kA 772 glob xs 10 8 48 16 1 2 59076837349 = true := by decide +kernel

end E99Hoop.PairCert.A_f8_3072
