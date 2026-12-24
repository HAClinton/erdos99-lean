import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_768
import E99Hoop.Cert.Data.G_R_F19
import E99Hoop.Cert.Data.G_R_F20
import E99Hoop.Cert.Data.G_R_F21
import E99Hoop.Cert.Data.G_R_F22
import E99Hoop.Cert.Data.G_R_F23
import E99Hoop.Cert.Data.G_R_F24
import E99Hoop.Cert.Data.G_R_I20
import E99Hoop.Cert.Data.G_R_I21
import E99Hoop.Cert.Data.G_R_I22
import E99Hoop.Cert.Data.G_R_I23
import E99Hoop.Cert.Data.G_R_I24

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR4752 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR4752 = true := by decide +kernel
theorem rR4752 : realOK R_f8_768.par kR 63605570460 1931006 gR4752 mR4752 = true := by decide +kernel
theorem kR4753 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR4753 = true := by decide +kernel
theorem rR4753 : realOK R_f8_768.par kR 63605570460 1931006 gR4753 mR4753 = true := by decide +kernel
theorem kR4942 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR4942 = true := by decide +kernel
theorem rR4942 : realOK R_f8_768.par kR 63605570460 1901384 gR4942 mR4942 = true := by decide +kernel
theorem kR4943 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR4943 = true := by decide +kernel
theorem rR4943 : realOK R_f8_768.par kR 63605570460 1901384 gR4943 mR4943 = true := by decide +kernel
theorem kR4944 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR4944 = true := by decide +kernel
theorem rR4944 : realOK R_f8_768.par kR 63605570460 1901384 gR4944 mR4944 = true := by decide +kernel
theorem kR5042 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5042 = true := by decide +kernel
theorem rR5042 : realOK R_f8_768.par kR 63605570460 1886904 gR5042 mR5042 = true := by decide +kernel
theorem kR5043 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5043 = true := by decide +kernel
theorem rR5043 : realOK R_f8_768.par kR 63605570460 1886904 gR5043 mR5043 = true := by decide +kernel
theorem kR5044 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5044 = true := by decide +kernel
theorem rR5044 : realOK R_f8_768.par kR 63605570460 1886904 gR5044 mR5044 = true := by decide +kernel
theorem kR5045 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5045 = true := by decide +kernel
theorem rR5045 : realOK R_f8_768.par kR 63605570460 1886904 gR5045 mR5045 = true := by decide +kernel
theorem kR5140 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5140 = true := by decide +kernel
theorem rR5140 : realOK R_f8_768.par kR 63605570460 1872636 gR5140 mR5140 = true := by decide +kernel
theorem kR5141 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5141 = true := by decide +kernel
theorem rR5141 : realOK R_f8_768.par kR 63605570460 1872636 gR5141 mR5141 = true := by decide +kernel
theorem kR5142 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5142 = true := by decide +kernel
theorem rR5142 : realOK R_f8_768.par kR 63605570460 1872636 gR5142 mR5142 = true := by decide +kernel
theorem kR5232 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5232 = true := by decide +kernel
theorem rR5232 : realOK R_f8_768.par kR 63605570460 1858574 gR5232 mR5232 = true := by decide +kernel
theorem kR5323 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5323 = true := by decide +kernel
theorem rR5323 : realOK R_f8_768.par kR 63605570460 1844712 gR5323 mR5323 = true := by decide +kernel
theorem kR5347 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5347 = true := by decide +kernel
theorem rR5347 : realOK R_f8_768.par kR 63605570460 1837854 gR5347 mR5347 = true := by decide +kernel
theorem kR5348 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5348 = true := by decide +kernel
theorem rR5348 : realOK R_f8_768.par kR 63605570460 1837854 gR5348 mR5348 = true := by decide +kernel
theorem kR5420 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5420 = true := by decide +kernel
theorem rR5420 : realOK R_f8_768.par kR 63605570460 1831043 gR5420 mR5420 = true := by decide +kernel
theorem kR5421 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5421 = true := by decide +kernel
theorem rR5421 : realOK R_f8_768.par kR 63605570460 1831043 gR5421 mR5421 = true := by decide +kernel
theorem kR5422 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5422 = true := by decide +kernel
theorem rR5422 : realOK R_f8_768.par kR 63605570460 1831043 gR5422 mR5422 = true := by decide +kernel
theorem kR5423 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5423 = true := by decide +kernel
theorem rR5423 : realOK R_f8_768.par kR 63605570460 1831043 gR5423 mR5423 = true := by decide +kernel
theorem kR5424 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5424 = true := by decide +kernel
theorem rR5424 : realOK R_f8_768.par kR 63605570460 1831043 gR5424 mR5424 = true := by decide +kernel
theorem kR5425 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5425 = true := by decide +kernel
theorem rR5425 : realOK R_f8_768.par kR 63605570460 1831043 gR5425 mR5425 = true := by decide +kernel
theorem kR5426 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5426 = true := by decide +kernel
theorem rR5426 : realOK R_f8_768.par kR 63605570460 1831043 gR5426 mR5426 = true := by decide +kernel
theorem kR5463 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5463 = true := by decide +kernel
theorem rR5463 : realOK R_f8_768.par kR 63605570460 1824280 gR5463 mR5463 = true := by decide +kernel
theorem kR5534 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5534 = true := by decide +kernel
theorem rR5534 : realOK R_f8_768.par kR 63605570460 1817563 gR5534 mR5534 = true := by decide +kernel
theorem kR5535 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5535 = true := by decide +kernel
theorem rR5535 : realOK R_f8_768.par kR 63605570460 1817563 gR5535 mR5535 = true := by decide +kernel
theorem kR5536 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5536 = true := by decide +kernel
theorem rR5536 : realOK R_f8_768.par kR 63605570460 1817563 gR5536 mR5536 = true := by decide +kernel
theorem kR5537 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5537 = true := by decide +kernel
theorem rR5537 : realOK R_f8_768.par kR 63605570460 1817563 gR5537 mR5537 = true := by decide +kernel
theorem kR5538 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5538 = true := by decide +kernel
theorem rR5538 : realOK R_f8_768.par kR 63605570460 1817563 gR5538 mR5538 = true := by decide +kernel
theorem kR5539 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5539 = true := by decide +kernel
theorem rR5539 : realOK R_f8_768.par kR 63605570460 1817563 gR5539 mR5539 = true := by decide +kernel
theorem kR5540 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5540 = true := by decide +kernel
theorem rR5540 : realOK R_f8_768.par kR 63605570460 1817563 gR5540 mR5540 = true := by decide +kernel
theorem kR5541 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5541 = true := by decide +kernel
theorem rR5541 : realOK R_f8_768.par kR 63605570460 1817563 gR5541 mR5541 = true := by decide +kernel
theorem kR5584 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5584 = true := by decide +kernel
theorem rR5584 : realOK R_f8_768.par kR 63605570460 1810892 gR5584 mR5584 = true := by decide +kernel
theorem kR5585 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5585 = true := by decide +kernel
theorem rR5585 : realOK R_f8_768.par kR 63605570460 1810892 gR5585 mR5585 = true := by decide +kernel
theorem kR5649 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5649 = true := by decide +kernel
theorem rR5649 : realOK R_f8_768.par kR 63605570460 1804266 gR5649 mR5649 = true := by decide +kernel
theorem kR5650 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5650 = true := by decide +kernel
theorem rR5650 : realOK R_f8_768.par kR 63605570460 1804266 gR5650 mR5650 = true := by decide +kernel
theorem kR5651 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5651 = true := by decide +kernel
theorem rR5651 : realOK R_f8_768.par kR 63605570460 1804266 gR5651 mR5651 = true := by decide +kernel
theorem kR5652 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5652 = true := by decide +kernel
theorem rR5652 : realOK R_f8_768.par kR 63605570460 1804266 gR5652 mR5652 = true := by decide +kernel
theorem kR5653 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5653 = true := by decide +kernel
theorem rR5653 : realOK R_f8_768.par kR 63605570460 1804266 gR5653 mR5653 = true := by decide +kernel
theorem kR5707 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5707 = true := by decide +kernel
theorem rR5707 : realOK R_f8_768.par kR 63605570460 1797684 gR5707 mR5707 = true := by decide +kernel
theorem kR5708 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5708 = true := by decide +kernel
theorem rR5708 : realOK R_f8_768.par kR 63605570460 1797684 gR5708 mR5708 = true := by decide +kernel
theorem kR5775 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5775 = true := by decide +kernel
theorem rR5775 : realOK R_f8_768.par kR 63605570460 1791146 gR5775 mR5775 = true := by decide +kernel
theorem kR5776 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5776 = true := by decide +kernel
theorem rR5776 : realOK R_f8_768.par kR 63605570460 1791146 gR5776 mR5776 = true := by decide +kernel
theorem kR5777 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5777 = true := by decide +kernel
theorem rR5777 : realOK R_f8_768.par kR 63605570460 1791146 gR5777 mR5777 = true := by decide +kernel
theorem kR5778 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5778 = true := by decide +kernel
theorem rR5778 : realOK R_f8_768.par kR 63605570460 1791146 gR5778 mR5778 = true := by decide +kernel
theorem kR5779 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5779 = true := by decide +kernel
theorem rR5779 : realOK R_f8_768.par kR 63605570460 1791146 gR5779 mR5779 = true := by decide +kernel
theorem kR5780 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5780 = true := by decide +kernel
theorem rR5780 : realOK R_f8_768.par kR 63605570460 1791146 gR5780 mR5780 = true := by decide +kernel
theorem kR5838 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5838 = true := by decide +kernel
theorem rR5838 : realOK R_f8_768.par kR 63605570460 1784651 gR5838 mR5838 = true := by decide +kernel
theorem kR5894 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR5894 = true := by decide +kernel
theorem rR5894 : realOK R_f8_768.par kR 63605570460 1778199 gR5894 mR5894 = true := by decide +kernel

end E99Hoop.PairCert
