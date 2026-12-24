import E99Hoop.Cert.SmallKernel
import E99Hoop.Cert.Data.L_A_c7_1536

/-! The small tables of the layout A_c7_1536: helper I's kernel check. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert.A_c7_1536

theorem small_ok : smallOK par kA 772 glob xs 5 7 48 8 4 25 70794892295905 = true := by decide +kernel

end E99Hoop.PairCert.A_c7_1536
