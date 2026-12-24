import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_3072
import E99Hoop.Cert.Data.G_R_F31
import E99Hoop.Cert.Data.G_R_I30
import E99Hoop.Cert.Data.G_R_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR8285 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR8285 = true := by decide +kernel
theorem rR8285 : realOK R_f8_3072.par kR 63605570460 1640257 gR8285 mR8285 = true := by decide +kernel
theorem kR8286 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR8286 = true := by decide +kernel
theorem rR8286 : realOK R_f8_3072.par kR 63605570460 1640257 gR8286 mR8286 = true := by decide +kernel
theorem kR8287 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR8287 = true := by decide +kernel
theorem rR8287 : realOK R_f8_3072.par kR 63605570460 1640257 gR8287 mR8287 = true := by decide +kernel
theorem kR8288 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR8288 = true := by decide +kernel
theorem rR8288 : realOK R_f8_3072.par kR 63605570460 1640257 gR8288 mR8288 = true := by decide +kernel
theorem kR8717 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR8717 = true := by decide +kernel
theorem rR8717 : realOK R_f8_3072.par kR 63605570460 1623570 gR8717 mR8717 = true := by decide +kernel
theorem kR9028 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9028 = true := by decide +kernel
theorem rR9028 : realOK R_f8_3072.par kR 63605570460 1616695 gR9028 mR9028 = true := by decide +kernel
theorem kR9250 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9250 = true := by decide +kernel
theorem rR9250 : realOK R_f8_3072.par kR 63605570460 1612592 gR9250 mR9250 = true := by decide +kernel
theorem kR9493 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9493 = true := by decide +kernel
theorem rR9493 : realOK R_f8_3072.par kR 63605570460 1607146 gR9493 mR9493 = true := by decide +kernel
theorem kR9494 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9494 = true := by decide +kernel
theorem rR9494 : realOK R_f8_3072.par kR 63605570460 1607146 gR9494 mR9494 = true := by decide +kernel
theorem kR9495 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9495 = true := by decide +kernel
theorem rR9495 : realOK R_f8_3072.par kR 63605570460 1607146 gR9495 mR9495 = true := by decide +kernel
theorem kR9562 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9562 = true := by decide +kernel
theorem rR9562 : realOK R_f8_3072.par kR 63605570460 1605789 gR9562 mR9562 = true := by decide +kernel
theorem kR9633 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9633 = true := by decide +kernel
theorem rR9633 : realOK R_f8_3072.par kR 63605570460 1604433 gR9633 mR9633 = true := by decide +kernel
theorem kR9699 : groupOK R_f8_3072.con R_f8_3072.glob R_f8_3072.circ R_f8_3072.xs gR9699 = true := by decide +kernel
theorem rR9699 : realOK R_f8_3072.par kR 63605570460 1603080 gR9699 mR9699 = true := by decide +kernel

end E99Hoop.PairCert
