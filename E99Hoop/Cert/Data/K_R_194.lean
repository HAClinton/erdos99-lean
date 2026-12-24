import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR9908 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9908 = true := by decide +kernel
theorem rR9908 : realOK R_f8_3072.par kR 63605570460 1601781 gR9908 mR9908 = true := by decide +kernel
theorem kR9909 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9909 = true := by decide +kernel
theorem rR9909 : realOK R_f8_3072.par kR 63605570460 1601781 gR9909 mR9909 = true := by decide +kernel
theorem kR9910 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9910 = true := by decide +kernel
theorem rR9910 : realOK R_f8_3072.par kR 63605570460 1601781 gR9910 mR9910 = true := by decide +kernel
theorem kR9911 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9911 = true := by decide +kernel
theorem rR9911 : realOK R_f8_3072.par kR 63605570460 1601781 gR9911 mR9911 = true := by decide +kernel
theorem kR9912 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9912 = true := by decide +kernel
theorem rR9912 : realOK R_f8_3072.par kR 63605570460 1601781 gR9912 mR9912 = true := by decide +kernel
theorem kR9913 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9913 = true := by decide +kernel
theorem rR9913 : realOK R_f8_3072.par kR 63605570460 1601770 gR9913 mR9913 = true := by decide +kernel
theorem kR9914 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9914 = true := by decide +kernel
theorem rR9914 : realOK R_f8_3072.par kR 63605570460 1601770 gR9914 mR9914 = true := by decide +kernel
theorem kR9915 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9915 = true := by decide +kernel
theorem rR9915 : realOK R_f8_3072.par kR 63605570460 1601770 gR9915 mR9915 = true := by decide +kernel
theorem kR9916 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9916 = true := by decide +kernel
theorem rR9916 : realOK R_f8_3072.par kR 63605570460 1601770 gR9916 mR9916 = true := by decide +kernel

end E99Hoop.PairCert
