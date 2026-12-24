import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_1536
import E99Hoop.Cert.Data.G_R_F03
import E99Hoop.Cert.Data.G_R_F05
import E99Hoop.Cert.Data.G_R_F06
import E99Hoop.Cert.Data.G_R_F08
import E99Hoop.Cert.Data.G_R_F09
import E99Hoop.Cert.Data.G_R_F11
import E99Hoop.Cert.Data.G_R_F14
import E99Hoop.Cert.Data.G_R_I02
import E99Hoop.Cert.Data.G_R_I03
import E99Hoop.Cert.Data.G_R_I04
import E99Hoop.Cert.Data.G_R_I05
import E99Hoop.Cert.Data.G_R_I06
import E99Hoop.Cert.Data.G_R_I07
import E99Hoop.Cert.Data.G_R_I08
import E99Hoop.Cert.Data.G_R_I13

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR1673 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR1673 = true := by decide +kernel
theorem rR1673 : realOK R_f8_1536.par kR 63605570460 2617032 gR1673 mR1673 = true := by decide +kernel
theorem kR1704 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR1704 = true := by decide +kernel
theorem rR1704 : realOK R_f8_1536.par kR 63605570460 2602446 gR1704 mR1704 = true := by decide +kernel
theorem kR1817 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR1817 = true := by decide +kernel
theorem rR1817 : realOK R_f8_1536.par kR 63605570460 2588049 gR1817 mR1817 = true := by decide +kernel
theorem kR1818 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR1818 = true := by decide +kernel
theorem rR1818 : realOK R_f8_1536.par kR 63605570460 2588049 gR1818 mR1818 = true := by decide +kernel
theorem kR1949 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR1949 = true := by decide +kernel
theorem rR1949 : realOK R_f8_1536.par kR 63605570460 2559805 gR1949 mR1949 = true := by decide +kernel
theorem kR1950 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR1950 = true := by decide +kernel
theorem rR1950 : realOK R_f8_1536.par kR 63605570460 2559805 gR1950 mR1950 = true := by decide +kernel
theorem kR2091 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2091 = true := by decide +kernel
theorem rR2091 : realOK R_f8_1536.par kR 63605570460 2518758 gR2091 mR2091 = true := by decide +kernel
theorem kR2196 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2196 = true := by decide +kernel
theorem rR2196 : realOK R_f8_1536.par kR 63605570460 2505413 gR2196 mR2196 = true := by decide +kernel
theorem kR2320 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2320 = true := by decide +kernel
theorem rR2320 : realOK R_f8_1536.par kR 63605570460 2479208 gR2320 mR2320 = true := by decide +kernel
theorem kR2321 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2321 = true := by decide +kernel
theorem rR2321 : realOK R_f8_1536.par kR 63605570460 2479208 gR2321 mR2321 = true := by decide +kernel
theorem kR2322 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2322 = true := by decide +kernel
theorem rR2322 : realOK R_f8_1536.par kR 63605570460 2479208 gR2322 mR2322 = true := by decide +kernel
theorem kR2472 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2472 = true := by decide +kernel
theorem rR2472 : realOK R_f8_1536.par kR 63605570460 2441064 gR2472 mR2472 = true := by decide +kernel
theorem kR2578 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2578 = true := by decide +kernel
theorem rR2578 : realOK R_f8_1536.par kR 63605570460 2428647 gR2578 mR2578 = true := by decide +kernel
theorem kR2579 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2579 = true := by decide +kernel
theorem rR2579 : realOK R_f8_1536.par kR 63605570460 2428647 gR2579 mR2579 = true := by decide +kernel
theorem kR2703 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2703 = true := by decide +kernel
theorem rR2703 : realOK R_f8_1536.par kR 63605570460 2392249 gR2703 mR2703 = true := by decide +kernel
theorem kR2872 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2872 = true := by decide +kernel
theorem rR2872 : realOK R_f8_1536.par kR 63605570460 2357073 gR2872 mR2872 = true := by decide +kernel
theorem kR2969 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2969 = true := by decide +kernel
theorem rR2969 : realOK R_f8_1536.par kR 63605570460 2334267 gR2969 mR2969 = true := by decide +kernel
theorem kR2970 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2970 = true := by decide +kernel
theorem rR2970 : realOK R_f8_1536.par kR 63605570460 2334267 gR2970 mR2970 = true := by decide +kernel
theorem kR2980 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR2980 = true := by decide +kernel
theorem rR2980 : realOK R_f8_1536.par kR 63605570460 2323049 gR2980 mR2980 = true := by decide +kernel
theorem kR3040 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3040 = true := by decide +kernel
theorem rR3040 : realOK R_f8_1536.par kR 63605570460 2311953 gR3040 mR3040 = true := by decide +kernel
theorem kR3136 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3136 = true := by decide +kernel
theorem rR3136 : realOK R_f8_1536.par kR 63605570460 2290113 gR3136 mR3136 = true := by decide +kernel
theorem kR3444 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3444 = true := by decide +kernel
theorem rR3444 : realOK R_f8_1536.par kR 63605570460 2207160 gR3444 mR3444 = true := by decide +kernel
theorem kR3794 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3794 = true := by decide +kernel
theorem rR3794 : realOK R_f8_1536.par kR 63605570460 2112270 gR3794 mR3794 = true := by decide +kernel
theorem kR3795 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3795 = true := by decide +kernel
theorem rR3795 : realOK R_f8_1536.par kR 63605570460 2112270 gR3795 mR3795 = true := by decide +kernel
theorem kR3877 : groupOK R_f8_1536.con R_f8_1536.glob R_f8_1536.circ R_f8_1536.xs gR3877 = true := by decide +kernel
theorem rR3877 : realOK R_f8_1536.par kR 63605570460 2094334 gR3877 mR3877 = true := by decide +kernel

end E99Hoop.PairCert
