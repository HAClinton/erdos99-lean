import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_1536
import E99Hoop.Cert.Data.G_A_F03
import E99Hoop.Cert.Data.G_A_F04
import E99Hoop.Cert.Data.G_A_F05
import E99Hoop.Cert.Data.G_A_F06
import E99Hoop.Cert.Data.G_A_F07
import E99Hoop.Cert.Data.G_A_I02
import E99Hoop.Cert.Data.G_A_I03
import E99Hoop.Cert.Data.G_A_I04
import E99Hoop.Cert.Data.G_A_I06

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA1600 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1600 = true := by decide +kernel
theorem rA1600 : realOK A_f8_1536.par kA 59076837349 2624398 gA1600 mA1600 = true := by decide +kernel
theorem kA1714 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1714 = true := by decide +kernel
theorem rA1714 : realOK A_f8_1536.par kA 59076837349 2609715 gA1714 mA1714 = true := by decide +kernel
theorem kA1740 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1740 = true := by decide +kernel
theorem rA1740 : realOK A_f8_1536.par kA 59076837349 2602446 gA1740 mA1740 = true := by decide +kernel
theorem kA1855 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1855 = true := by decide +kernel
theorem rA1855 : realOK A_f8_1536.par kA 59076837349 2588049 gA1855 mA1855 = true := by decide +kernel
theorem kA1864 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1864 = true := by decide +kernel
theorem rA1864 : realOK A_f8_1536.par kA 59076837349 2580920 gA1864 mA1864 = true := by decide +kernel
theorem kA1888 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1888 = true := by decide +kernel
theorem rA1888 : realOK A_f8_1536.par kA 59076837349 2573836 gA1888 mA1888 = true := by decide +kernel
theorem kA1897 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA1897 = true := by decide +kernel
theorem rA1897 : realOK A_f8_1536.par kA 59076837349 2566798 gA1897 mA1897 = true := by decide +kernel
theorem kA2000 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2000 = true := by decide +kernel
theorem rA2000 : realOK A_f8_1536.par kA 59076837349 2559805 gA2000 mA2000 = true := by decide +kernel
theorem kA2001 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2001 = true := by decide +kernel
theorem rA2001 : realOK A_f8_1536.par kA 59076837349 2559805 gA2001 mA2001 = true := by decide +kernel
theorem kA2139 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2139 = true := by decide +kernel
theorem rA2139 : realOK A_f8_1536.par kA 59076837349 2532269 gA2139 mA2139 = true := by decide +kernel
theorem kA2140 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2140 = true := by decide +kernel
theorem rA2140 : realOK A_f8_1536.par kA 59076837349 2532269 gA2140 mA2140 = true := by decide +kernel
theorem kA2167 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2167 = true := by decide +kernel
theorem rA2167 : realOK A_f8_1536.par kA 59076837349 2518758 gA2167 mA2167 = true := by decide +kernel
theorem kA2168 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2168 = true := by decide +kernel
theorem rA2168 : realOK A_f8_1536.par kA 59076837349 2518758 gA2168 mA2168 = true := by decide +kernel
theorem kA2270 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2270 = true := by decide +kernel
theorem rA2270 : realOK A_f8_1536.par kA 59076837349 2505413 gA2270 mA2270 = true := by decide +kernel
theorem kA2271 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2271 = true := by decide +kernel
theorem rA2271 : realOK A_f8_1536.par kA 59076837349 2505413 gA2271 mA2271 = true := by decide +kernel
theorem kA2392 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2392 = true := by decide +kernel
theorem rA2392 : realOK A_f8_1536.par kA 59076837349 2479208 gA2392 mA2392 = true := by decide +kernel
theorem kA2631 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2631 = true := by decide +kernel
theorem rA2631 : realOK A_f8_1536.par kA 59076837349 2428647 gA2631 mA2631 = true := by decide +kernel
theorem kA2632 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2632 = true := by decide +kernel
theorem rA2632 : realOK A_f8_1536.par kA 59076837349 2428647 gA2632 mA2632 = true := by decide +kernel
theorem kA2633 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2633 = true := by decide +kernel
theorem rA2633 : realOK A_f8_1536.par kA 59076837349 2428647 gA2633 mA2633 = true := by decide +kernel
theorem kA2730 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2730 = true := by decide +kernel
theorem rA2730 : realOK A_f8_1536.par kA 59076837349 2404243 gA2730 mA2730 = true := by decide +kernel
theorem kA2731 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2731 = true := by decide +kernel
theorem rA2731 : realOK A_f8_1536.par kA 59076837349 2404243 gA2731 mA2731 = true := by decide +kernel
theorem kA2840 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2840 = true := by decide +kernel
theorem rA2840 : realOK A_f8_1536.par kA 59076837349 2380392 gA2840 mA2840 = true := by decide +kernel
theorem kA2841 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2841 = true := by decide +kernel
theorem rA2841 : realOK A_f8_1536.par kA 59076837349 2380392 gA2841 mA2841 = true := by decide +kernel
theorem kA2842 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2842 = true := by decide +kernel
theorem rA2842 : realOK A_f8_1536.par kA 59076837349 2380392 gA2842 mA2842 = true := by decide +kernel
theorem kA2843 : groupOK A_f8_1536.con A_f8_1536.glob A_f8_1536.circ A_f8_1536.xs gA2843 = true := by decide +kernel
theorem rA2843 : realOK A_f8_1536.par kA 59076837349 2380392 gA2843 mA2843 = true := by decide +kernel

end E99Hoop.PairCert
