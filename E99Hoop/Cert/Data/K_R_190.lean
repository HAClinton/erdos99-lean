import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9754 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9754 = true := by decide +kernel
theorem rR9754 : realOK R_f8_3072.par kR 63605570460 1602404 gR9754 mR9754 = true := by decide +kernel
theorem kR9755 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9755 = true := by decide +kernel
theorem rR9755 : realOK R_f8_3072.par kR 63605570460 1602404 gR9755 mR9755 = true := by decide +kernel
theorem kR9798 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9798 = true := by decide +kernel
theorem rR9798 : realOK R_f8_3072.par kR 63605570460 1602066 gR9798 mR9798 = true := by decide +kernel
theorem kR9815 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9815 = true := by decide +kernel
theorem rR9815 : realOK R_f8_3072.par kR 63605570460 1601981 gR9815 mR9815 = true := by decide +kernel
theorem kR9816 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9816 = true := by decide +kernel
theorem rR9816 : realOK R_f8_3072.par kR 63605570460 1601981 gR9816 mR9816 = true := by decide +kernel
theorem kR9817 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9817 = true := by decide +kernel
theorem rR9817 : realOK R_f8_3072.par kR 63605570460 1601981 gR9817 mR9817 = true := by decide +kernel
theorem kR9818 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9818 = true := by decide +kernel
theorem rR9818 : realOK R_f8_3072.par kR 63605570460 1601981 gR9818 mR9818 = true := by decide +kernel
theorem kR9837 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9837 = true := by decide +kernel
theorem rR9837 : realOK R_f8_3072.par kR 63605570460 1601897 gR9837 mR9837 = true := by decide +kernel

end E99Hoop.PairCert
