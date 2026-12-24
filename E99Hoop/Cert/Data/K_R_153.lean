import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_1536
import E99Hoop.Cert.Data.G_R_F23
import E99Hoop.Cert.Data.G_R_F24
import E99Hoop.Cert.Data.G_R_I21
import E99Hoop.Cert.Data.G_R_I22
import E99Hoop.Cert.Data.G_R_I23
import E99Hoop.Cert.Data.G_R_I24
import E99Hoop.Cert.Data.G_R_I25

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR5234 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5234 = true := by decide +kernel
theorem rR5234 : realOK R_f8_1536.par kR 63605570460 1858574 gR5234 mR5234 = true := by decide +kernel
theorem kR5235 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5235 = true := by decide +kernel
theorem rR5235 : realOK R_f8_1536.par kR 63605570460 1858574 gR5235 mR5235 = true := by decide +kernel
theorem kR5427 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5427 = true := by decide +kernel
theorem rR5427 : realOK R_f8_1536.par kR 63605570460 1831043 gR5427 mR5427 = true := by decide +kernel
theorem kR5428 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5428 = true := by decide +kernel
theorem rR5428 : realOK R_f8_1536.par kR 63605570460 1831043 gR5428 mR5428 = true := by decide +kernel
theorem kR5429 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5429 = true := by decide +kernel
theorem rR5429 : realOK R_f8_1536.par kR 63605570460 1831043 gR5429 mR5429 = true := by decide +kernel
theorem kR5430 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5430 = true := by decide +kernel
theorem rR5430 : realOK R_f8_1536.par kR 63605570460 1831043 gR5430 mR5430 = true := by decide +kernel
theorem kR5431 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5431 = true := by decide +kernel
theorem rR5431 : realOK R_f8_1536.par kR 63605570460 1831043 gR5431 mR5431 = true := by decide +kernel
theorem kR5542 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5542 = true := by decide +kernel
theorem rR5542 : realOK R_f8_1536.par kR 63605570460 1817563 gR5542 mR5542 = true := by decide +kernel
theorem kR5543 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5543 = true := by decide +kernel
theorem rR5543 : realOK R_f8_1536.par kR 63605570460 1817563 gR5543 mR5543 = true := by decide +kernel
theorem kR5544 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5544 = true := by decide +kernel
theorem rR5544 : realOK R_f8_1536.par kR 63605570460 1817563 gR5544 mR5544 = true := by decide +kernel
theorem kR5654 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5654 = true := by decide +kernel
theorem rR5654 : realOK R_f8_1536.par kR 63605570460 1804266 gR5654 mR5654 = true := by decide +kernel
theorem kR5781 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5781 = true := by decide +kernel
theorem rR5781 : realOK R_f8_1536.par kR 63605570460 1791146 gR5781 mR5781 = true := by decide +kernel
theorem kR5782 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5782 = true := by decide +kernel
theorem rR5782 : realOK R_f8_1536.par kR 63605570460 1791146 gR5782 mR5782 = true := by decide +kernel
theorem kR5783 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5783 = true := by decide +kernel
theorem rR5783 : realOK R_f8_1536.par kR 63605570460 1791146 gR5783 mR5783 = true := by decide +kernel
theorem kR5839 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5839 = true := by decide +kernel
theorem rR5839 : realOK R_f8_1536.par kR 63605570460 1784651 gR5839 mR5839 = true := by decide +kernel
theorem kR5954 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5954 = true := by decide +kernel
theorem rR5954 : realOK R_f8_1536.par kR 63605570460 1771788 gR5954 mR5954 = true := by decide +kernel
theorem kR5955 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR5955 = true := by decide +kernel
theorem rR5955 : realOK R_f8_1536.par kR 63605570460 1771788 gR5955 mR5955 = true := by decide +kernel
theorem kR6101 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6101 = true := by decide +kernel
theorem rR6101 : realOK R_f8_1536.par kR 63605570460 1759091 gR6101 mR6101 = true := by decide +kernel
theorem kR6204 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6204 = true := by decide +kernel
theorem rR6204 : realOK R_f8_1536.par kR 63605570460 1752803 gR6204 mR6204 = true := by decide +kernel
theorem kR6205 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6205 = true := by decide +kernel
theorem rR6205 : realOK R_f8_1536.par kR 63605570460 1752803 gR6205 mR6205 = true := by decide +kernel
theorem kR6206 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6206 = true := by decide +kernel
theorem rR6206 : realOK R_f8_1536.par kR 63605570460 1752803 gR6206 mR6206 = true := by decide +kernel
theorem kR6207 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6207 = true := by decide +kernel
theorem rR6207 : realOK R_f8_1536.par kR 63605570460 1752803 gR6207 mR6207 = true := by decide +kernel
theorem kR6294 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6294 = true := by decide +kernel
theorem rR6294 : realOK R_f8_1536.par kR 63605570460 1746554 gR6294 mR6294 = true := by decide +kernel
theorem kR6295 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6295 = true := by decide +kernel
theorem rR6295 : realOK R_f8_1536.par kR 63605570460 1746554 gR6295 mR6295 = true := by decide +kernel
theorem kR6296 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR6296 = true := by decide +kernel
theorem rR6296 : realOK R_f8_1536.par kR 63605570460 1746554 gR6296 mR6296 = true := by decide +kernel

end E99Hoop.PairCert
