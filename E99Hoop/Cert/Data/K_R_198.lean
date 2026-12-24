import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_f8_768
import E99Hoop.Cert.Data.G_R_F02
import E99Hoop.Cert.Data.G_R_F03
import E99Hoop.Cert.Data.G_R_F04
import E99Hoop.Cert.Data.G_R_F05
import E99Hoop.Cert.Data.G_R_I00
import E99Hoop.Cert.Data.G_R_I01
import E99Hoop.Cert.Data.G_R_I02
import E99Hoop.Cert.Data.G_R_I04
import E99Hoop.Cert.Data.G_R_I05

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR829 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR829 = true := by decide +kernel
theorem rR829 : realOK R_f8_768.par kR 63605570460 2732896 gR829 mR829 = true := by decide +kernel
theorem kR830 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR830 = true := by decide +kernel
theorem rR830 : realOK R_f8_768.par kR 63605570460 2732896 gR830 mR830 = true := by decide +kernel
theorem kR837 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR837 = true := by decide +kernel
theorem rR837 : realOK R_f8_768.par kR 63605570460 2728838 gR837 mR837 = true := by decide +kernel
theorem kR930 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR930 = true := by decide +kernel
theorem rR930 : realOK R_f8_768.par kR 63605570460 2724795 gR930 mR930 = true := by decide +kernel
theorem kR931 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR931 = true := by decide +kernel
theorem rR931 : realOK R_f8_768.par kR 63605570460 2724795 gR931 mR931 = true := by decide +kernel
theorem kR932 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR932 = true := by decide +kernel
theorem rR932 : realOK R_f8_768.par kR 63605570460 2724795 gR932 mR932 = true := by decide +kernel
theorem kR933 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR933 = true := by decide +kernel
theorem rR933 : realOK R_f8_768.par kR 63605570460 2724795 gR933 mR933 = true := by decide +kernel
theorem kR947 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR947 = true := by decide +kernel
theorem rR947 : realOK R_f8_768.par kR 63605570460 2720765 gR947 mR947 = true := by decide +kernel
theorem kR948 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR948 = true := by decide +kernel
theorem rR948 : realOK R_f8_768.par kR 63605570460 2720765 gR948 mR948 = true := by decide +kernel
theorem kR968 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR968 = true := by decide +kernel
theorem rR968 : realOK R_f8_768.par kR 63605570460 2716750 gR968 mR968 = true := by decide +kernel
theorem kR969 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR969 = true := by decide +kernel
theorem rR969 : realOK R_f8_768.par kR 63605570460 2716750 gR969 mR969 = true := by decide +kernel
theorem kR970 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR970 = true := by decide +kernel
theorem rR970 : realOK R_f8_768.par kR 63605570460 2716750 gR970 mR970 = true := by decide +kernel
theorem kR1123 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1123 = true := by decide +kernel
theorem rR1123 : realOK R_f8_768.par kR 63605570460 2700828 gR1123 mR1123 = true := by decide +kernel
theorem kR1124 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1124 = true := by decide +kernel
theorem rR1124 : realOK R_f8_768.par kR 63605570460 2700828 gR1124 mR1124 = true := by decide +kernel
theorem kR1125 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1125 = true := by decide +kernel
theorem rR1125 : realOK R_f8_768.par kR 63605570460 2700828 gR1125 mR1125 = true := by decide +kernel
theorem kR1202 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1202 = true := by decide +kernel
theorem rR1202 : realOK R_f8_768.par kR 63605570460 2692949 gR1202 mR1202 = true := by decide +kernel
theorem kR1223 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1223 = true := by decide +kernel
theorem rR1223 : realOK R_f8_768.par kR 63605570460 2685124 gR1223 mR1223 = true := by decide +kernel
theorem kR1224 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1224 = true := by decide +kernel
theorem rR1224 : realOK R_f8_768.par kR 63605570460 2685124 gR1224 mR1224 = true := by decide +kernel
theorem kR1225 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1225 = true := by decide +kernel
theorem rR1225 : realOK R_f8_768.par kR 63605570460 2685124 gR1225 mR1225 = true := by decide +kernel
theorem kR1340 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1340 = true := by decide +kernel
theorem rR1340 : realOK R_f8_768.par kR 63605570460 2677353 gR1340 mR1340 = true := by decide +kernel
theorem kR1341 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1341 = true := by decide +kernel
theorem rR1341 : realOK R_f8_768.par kR 63605570460 2677353 gR1341 mR1341 = true := by decide +kernel
theorem kR1342 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1342 = true := by decide +kernel
theorem rR1342 : realOK R_f8_768.par kR 63605570460 2677353 gR1342 mR1342 = true := by decide +kernel
theorem kR1343 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1343 = true := by decide +kernel
theorem rR1343 : realOK R_f8_768.par kR 63605570460 2677353 gR1343 mR1343 = true := by decide +kernel
theorem kR1519 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1519 = true := by decide +kernel
theorem rR1519 : realOK R_f8_768.par kR 63605570460 2646789 gR1519 mR1519 = true := by decide +kernel
theorem kR1554 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1554 = true := by decide +kernel
theorem rR1554 : realOK R_f8_768.par kR 63605570460 2631812 gR1554 mR1554 = true := by decide +kernel
theorem kR1555 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1555 = true := by decide +kernel
theorem rR1555 : realOK R_f8_768.par kR 63605570460 2631812 gR1555 mR1555 = true := by decide +kernel
theorem kR1562 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1562 = true := by decide +kernel
theorem rR1562 : realOK R_f8_768.par kR 63605570460 2624398 gR1562 mR1562 = true := by decide +kernel
theorem kR1671 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1671 = true := by decide +kernel
theorem rR1671 : realOK R_f8_768.par kR 63605570460 2617032 gR1671 mR1671 = true := by decide +kernel
theorem kR1672 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1672 = true := by decide +kernel
theorem rR1672 : realOK R_f8_768.par kR 63605570460 2617032 gR1672 mR1672 = true := by decide +kernel
theorem kR1703 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1703 = true := by decide +kernel
theorem rR1703 : realOK R_f8_768.par kR 63605570460 2602446 gR1703 mR1703 = true := by decide +kernel
theorem kR1708 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1708 = true := by decide +kernel
theorem rR1708 : realOK R_f8_768.par kR 63605570460 2595224 gR1708 mR1708 = true := by decide +kernel
theorem kR1815 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1815 = true := by decide +kernel
theorem rR1815 : realOK R_f8_768.par kR 63605570460 2588049 gR1815 mR1815 = true := by decide +kernel
theorem kR1816 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR1816 = true := by decide +kernel
theorem rR1816 : realOK R_f8_768.par kR 63605570460 2588049 gR1816 mR1816 = true := by decide +kernel
theorem kR2072 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2072 = true := by decide +kernel
theorem rR2072 : realOK R_f8_768.par kR 63605570460 2532269 gR2072 mR2072 = true := by decide +kernel
theorem kR2094 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2094 = true := by decide +kernel
theorem rR2094 : realOK R_f8_768.par kR 63605570460 2512065 gR2094 mR2094 = true := by decide +kernel
theorem kR2194 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2194 = true := by decide +kernel
theorem rR2194 : realOK R_f8_768.par kR 63605570460 2505413 gR2194 mR2194 = true := by decide +kernel
theorem kR2195 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2195 = true := by decide +kernel
theorem rR2195 : realOK R_f8_768.par kR 63605570460 2505413 gR2195 mR2195 = true := by decide +kernel
theorem kR2317 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2317 = true := by decide +kernel
theorem rR2317 : realOK R_f8_768.par kR 63605570460 2479208 gR2317 mR2317 = true := by decide +kernel
theorem kR2318 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2318 = true := by decide +kernel
theorem rR2318 : realOK R_f8_768.par kR 63605570460 2479208 gR2318 mR2318 = true := by decide +kernel
theorem kR2319 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2319 = true := by decide +kernel
theorem rR2319 : realOK R_f8_768.par kR 63605570460 2479208 gR2319 mR2319 = true := by decide +kernel
theorem kR2449 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2449 = true := by decide +kernel
theorem rR2449 : realOK R_f8_768.par kR 63605570460 2453628 gR2449 mR2449 = true := by decide +kernel
theorem kR2450 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2450 = true := by decide +kernel
theorem rR2450 : realOK R_f8_768.par kR 63605570460 2453628 gR2450 mR2450 = true := by decide +kernel
theorem kR2471 : groupOK R_f8_768.con R_f8_768.glob R_f8_768.circ R_f8_768.xs gR2471 = true := by decide +kernel
theorem rR2471 : realOK R_f8_768.par kR 63605570460 2441064 gR2471 mR2471 = true := by decide +kernel

end E99Hoop.PairCert
