import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9890 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9890 = true := by decide +kernel
theorem rR9890 : realOK R_f8_3072.par kR 63605570460 1601791 gR9890 mR9890 = true := by decide +kernel
theorem kR9891 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9891 = true := by decide +kernel
theorem rR9891 : realOK R_f8_3072.par kR 63605570460 1601791 gR9891 mR9891 = true := by decide +kernel
theorem kR9892 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9892 = true := by decide +kernel
theorem rR9892 : realOK R_f8_3072.par kR 63605570460 1601791 gR9892 mR9892 = true := by decide +kernel
theorem kR9893 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9893 = true := by decide +kernel
theorem rR9893 : realOK R_f8_3072.par kR 63605570460 1601791 gR9893 mR9893 = true := by decide +kernel
theorem kR9894 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9894 = true := by decide +kernel
theorem rR9894 : realOK R_f8_3072.par kR 63605570460 1601791 gR9894 mR9894 = true := by decide +kernel
theorem kR9895 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9895 = true := by decide +kernel
theorem rR9895 : realOK R_f8_3072.par kR 63605570460 1601791 gR9895 mR9895 = true := by decide +kernel
theorem kR9896 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9896 = true := by decide +kernel
theorem rR9896 : realOK R_f8_3072.par kR 63605570460 1601791 gR9896 mR9896 = true := by decide +kernel
theorem kR9897 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9897 = true := by decide +kernel
theorem rR9897 : realOK R_f8_3072.par kR 63605570460 1601791 gR9897 mR9897 = true := by decide +kernel
theorem kR9898 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9898 = true := by decide +kernel
theorem rR9898 : realOK R_f8_3072.par kR 63605570460 1601791 gR9898 mR9898 = true := by decide +kernel

end E99Hoop.PairCert
