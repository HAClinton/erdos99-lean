import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_1536
import E99Hoop.Cert.Data.G_R_F26
import E99Hoop.Cert.Data.G_R_F27
import E99Hoop.Cert.Data.G_R_I25
import E99Hoop.Cert.Data.G_R_I26
import E99Hoop.Cert.Data.G_R_I27
import E99Hoop.Cert.Data.G_R_I28

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR6297 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6297 = true := by decide +kernel
theorem rR6297 : realOK R_f8_1536.par kR 63605570460 1746554 gR6297 mR6297 = true := by decide +kernel
theorem kR6298 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6298 = true := by decide +kernel
theorem rR6298 : realOK R_f8_1536.par kR 63605570460 1746554 gR6298 mR6298 = true := by decide +kernel
theorem kR6377 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6377 = true := by decide +kernel
theorem rR6377 : realOK R_f8_1536.par kR 63605570460 1740344 gR6377 mR6377 = true := by decide +kernel
theorem kR6457 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6457 = true := by decide +kernel
theorem rR6457 : realOK R_f8_1536.par kR 63605570460 1734173 gR6457 mR6457 = true := by decide +kernel
theorem kR6458 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6458 = true := by decide +kernel
theorem rR6458 : realOK R_f8_1536.par kR 63605570460 1734173 gR6458 mR6458 = true := by decide +kernel
theorem kR6550 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6550 = true := by decide +kernel
theorem rR6550 : realOK R_f8_1536.par kR 63605570460 1728040 gR6550 mR6550 = true := by decide +kernel
theorem kR6670 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6670 = true := by decide +kernel
theorem rR6670 : realOK R_f8_1536.par kR 63605570460 1721944 gR6670 mR6670 = true := by decide +kernel
theorem kR6671 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6671 = true := by decide +kernel
theorem rR6671 : realOK R_f8_1536.par kR 63605570460 1721944 gR6671 mR6671 = true := by decide +kernel
theorem kR6672 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6672 = true := by decide +kernel
theorem rR6672 : realOK R_f8_1536.par kR 63605570460 1721944 gR6672 mR6672 = true := by decide +kernel
theorem kR6673 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6673 = true := by decide +kernel
theorem rR6673 : realOK R_f8_1536.par kR 63605570460 1721944 gR6673 mR6673 = true := by decide +kernel
theorem kR6674 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6674 = true := by decide +kernel
theorem rR6674 : realOK R_f8_1536.par kR 63605570460 1721944 gR6674 mR6674 = true := by decide +kernel
theorem kR6775 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6775 = true := by decide +kernel
theorem rR6775 : realOK R_f8_1536.par kR 63605570460 1715885 gR6775 mR6775 = true := by decide +kernel
theorem kR6776 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6776 = true := by decide +kernel
theorem rR6776 : realOK R_f8_1536.par kR 63605570460 1715885 gR6776 mR6776 = true := by decide +kernel
theorem kR6777 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6777 = true := by decide +kernel
theorem rR6777 : realOK R_f8_1536.par kR 63605570460 1715885 gR6777 mR6777 = true := by decide +kernel
theorem kR6786 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6786 = true := by decide +kernel
theorem rR6786 : realOK R_f8_1536.par kR 63605570460 1712870 gR6786 mR6786 = true := by decide +kernel
theorem kR6866 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6866 = true := by decide +kernel
theorem rR6866 : realOK R_f8_1536.par kR 63605570460 1709863 gR6866 mR6866 = true := by decide +kernel
theorem kR7123 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7123 = true := by decide +kernel
theorem rR7123 : realOK R_f8_1536.par kR 63605570460 1686127 gR7123 mR7123 = true := by decide +kernel
theorem kR7206 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7206 = true := by decide +kernel
theorem rR7206 : realOK R_f8_1536.par kR 63605570460 1680279 gR7206 mR7206 = true := by decide +kernel
theorem kR7207 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7207 = true := by decide +kernel
theorem rR7207 : realOK R_f8_1536.par kR 63605570460 1680279 gR7207 mR7207 = true := by decide +kernel
theorem kR7208 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7208 = true := by decide +kernel
theorem rR7208 : realOK R_f8_1536.par kR 63605570460 1680279 gR7208 mR7208 = true := by decide +kernel
theorem kR7307 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7307 = true := by decide +kernel
theorem rR7307 : realOK R_f8_1536.par kR 63605570460 1674465 gR7307 mR7307 = true := by decide +kernel
theorem kR7308 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7308 = true := by decide +kernel
theorem rR7308 : realOK R_f8_1536.par kR 63605570460 1674465 gR7308 mR7308 = true := by decide +kernel
theorem kR7309 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7309 = true := by decide +kernel
theorem rR7309 : realOK R_f8_1536.par kR 63605570460 1674465 gR7309 mR7309 = true := by decide +kernel
theorem kR7310 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7310 = true := by decide +kernel
theorem rR7310 : realOK R_f8_1536.par kR 63605570460 1674465 gR7310 mR7310 = true := by decide +kernel
theorem kR7311 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR7311 = true := by decide +kernel
theorem rR7311 : realOK R_f8_1536.par kR 63605570460 1674465 gR7311 mR7311 = true := by decide +kernel

end E99Hoop.PairCert
