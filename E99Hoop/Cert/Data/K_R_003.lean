import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_R_c7_1536
import E99Hoop.Cert.Data.G_R_F07
import E99Hoop.Cert.Data.G_R_F08
import E99Hoop.Cert.Data.G_R_F09
import E99Hoop.Cert.Data.G_R_F10
import E99Hoop.Cert.Data.G_R_F11
import E99Hoop.Cert.Data.G_R_F14
import E99Hoop.Cert.Data.G_R_F15
import E99Hoop.Cert.Data.G_R_F17
import E99Hoop.Cert.Data.G_R_F18
import E99Hoop.Cert.Data.G_R_F19
import E99Hoop.Cert.Data.G_R_F23
import E99Hoop.Cert.Data.G_R_F24
import E99Hoop.Cert.Data.G_R_F25
import E99Hoop.Cert.Data.G_R_I06
import E99Hoop.Cert.Data.G_R_I07
import E99Hoop.Cert.Data.G_R_I08
import E99Hoop.Cert.Data.G_R_I10
import E99Hoop.Cert.Data.G_R_I14
import E99Hoop.Cert.Data.G_R_I15
import E99Hoop.Cert.Data.G_R_I16
import E99Hoop.Cert.Data.G_R_I18
import E99Hoop.Cert.Data.G_R_I19
import E99Hoop.Cert.Data.G_R_I20
import E99Hoop.Cert.Data.G_R_I22
import E99Hoop.Cert.Data.G_R_I23
import E99Hoop.Cert.Data.G_R_I25

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kR2688 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR2688 = true := by decide +kernel
theorem rR2688 : realOK R_c7_1536.par kR 70867254411996 2404243 gR2688 mR2688 = true := by decide +kernel
theorem kR2689 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR2689 = true := by decide +kernel
theorem rR2689 : realOK R_c7_1536.par kR 70867254411996 2404243 gR2689 mR2689 = true := by decide +kernel
theorem kR2789 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR2789 = true := by decide +kernel
theorem rR2789 : realOK R_c7_1536.par kR 70867254411996 2380392 gR2789 mR2789 = true := by decide +kernel
theorem kR2801 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR2801 = true := by decide +kernel
theorem rR2801 : realOK R_c7_1536.par kR 70867254411996 2368667 gR2801 mR2801 = true := by decide +kernel
theorem kR2968 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR2968 = true := by decide +kernel
theorem rR2968 : realOK R_c7_1536.par kR 70867254411996 2334267 gR2968 mR2968 = true := by decide +kernel
theorem kR3035 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3035 = true := by decide +kernel
theorem rR3035 : realOK R_c7_1536.par kR 70867254411996 2311953 gR3035 mR3035 = true := by decide +kernel
theorem kR3135 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3135 = true := by decide +kernel
theorem rR3135 : realOK R_c7_1536.par kR 70867254411996 2290113 gR3135 mR3135 = true := by decide +kernel
theorem kR3288 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3288 = true := by decide +kernel
theorem rR3288 : realOK R_c7_1536.par kR 70867254411996 2247788 gR3288 mR3288 = true := by decide +kernel
theorem kR3289 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3289 = true := by decide +kernel
theorem rR3289 : realOK R_c7_1536.par kR 70867254411996 2247788 gR3289 mR3289 = true := by decide +kernel
theorem kR3352 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3352 = true := by decide +kernel
theorem rR3352 : realOK R_c7_1536.par kR 70867254411996 2227269 gR3352 mR3352 = true := by decide +kernel
theorem kR3441 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3441 = true := by decide +kernel
theorem rR3441 : realOK R_c7_1536.par kR 70867254411996 2207160 gR3441 mR3441 = true := by decide +kernel
theorem kR3875 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3875 = true := by decide +kernel
theorem rR3875 : realOK R_c7_1536.par kR 70867254411996 2094334 gR3875 mR3875 = true := by decide +kernel
theorem kR3945 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3945 = true := by decide +kernel
theorem rR3945 : realOK R_c7_1536.par kR 70867254411996 2076719 gR3945 mR3945 = true := by decide +kernel
theorem kR3946 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR3946 = true := by decide +kernel
theorem rR3946 : realOK R_c7_1536.par kR 70867254411996 2076719 gR3946 mR3946 = true := by decide +kernel
theorem kR4029 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4029 = true := by decide +kernel
theorem rR4029 : realOK R_c7_1536.par kR 70867254411996 2059414 gR4029 mR4029 = true := by decide +kernel
theorem kR4030 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4030 = true := by decide +kernel
theorem rR4030 : realOK R_c7_1536.par kR 70867254411996 2059414 gR4030 mR4030 = true := by decide +kernel
theorem kR4105 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4105 = true := by decide +kernel
theorem rR4105 : realOK R_c7_1536.par kR 70867254411996 2042409 gR4105 mR4105 = true := by decide +kernel
theorem kR4106 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4106 = true := by decide +kernel
theorem rR4106 : realOK R_c7_1536.par kR 70867254411996 2042409 gR4106 mR4106 = true := by decide +kernel
theorem kR4276 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4276 = true := by decide +kernel
theorem rR4276 : realOK R_c7_1536.par kR 70867254411996 2009261 gR4276 mR4276 = true := by decide +kernel
theorem kR4370 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4370 = true := by decide +kernel
theorem rR4370 : realOK R_c7_1536.par kR 70867254411996 1993099 gR4370 mR4370 = true := by decide +kernel
theorem kR4551 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4551 = true := by decide +kernel
theorem rR4551 : realOK R_c7_1536.par kR 70867254411996 1961558 gR4551 mR4551 = true := by decide +kernel
theorem kR4552 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4552 = true := by decide +kernel
theorem rR4552 : realOK R_c7_1536.par kR 70867254411996 1961558 gR4552 mR4552 = true := by decide +kernel
theorem kR4649 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4649 = true := by decide +kernel
theorem rR4649 : realOK R_c7_1536.par kR 70867254411996 1946162 gR4649 mR4649 = true := by decide +kernel
theorem kR4746 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4746 = true := by decide +kernel
theorem rR4746 : realOK R_c7_1536.par kR 70867254411996 1931006 gR4746 mR4746 = true := by decide +kernel
theorem kR4747 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4747 = true := by decide +kernel
theorem rR4747 : realOK R_c7_1536.par kR 70867254411996 1931006 gR4747 mR4747 = true := by decide +kernel
theorem kR4748 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4748 = true := by decide +kernel
theorem rR4748 : realOK R_c7_1536.par kR 70867254411996 1931006 gR4748 mR4748 = true := by decide +kernel
theorem kR4846 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4846 = true := by decide +kernel
theorem rR4846 : realOK R_c7_1536.par kR 70867254411996 1916082 gR4846 mR4846 = true := by decide +kernel
theorem kR4847 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4847 = true := by decide +kernel
theorem rR4847 : realOK R_c7_1536.par kR 70867254411996 1916082 gR4847 mR4847 = true := by decide +kernel
theorem kR4848 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR4848 = true := by decide +kernel
theorem rR4848 : realOK R_c7_1536.par kR 70867254411996 1916082 gR4848 mR4848 = true := by decide +kernel
theorem kR5038 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5038 = true := by decide +kernel
theorem rR5038 : realOK R_c7_1536.par kR 70867254411996 1886904 gR5038 mR5038 = true := by decide +kernel
theorem kR5039 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5039 = true := by decide +kernel
theorem rR5039 : realOK R_c7_1536.par kR 70867254411996 1886904 gR5039 mR5039 = true := by decide +kernel
theorem kR5040 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5040 = true := by decide +kernel
theorem rR5040 : realOK R_c7_1536.par kR 70867254411996 1886904 gR5040 mR5040 = true := by decide +kernel
theorem kR5041 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5041 = true := by decide +kernel
theorem rR5041 : realOK R_c7_1536.par kR 70867254411996 1886904 gR5041 mR5041 = true := by decide +kernel
theorem kR5418 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5418 = true := by decide +kernel
theorem rR5418 : realOK R_c7_1536.par kR 70867254411996 1831043 gR5418 mR5418 = true := by decide +kernel
theorem kR5419 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5419 = true := by decide +kernel
theorem rR5419 : realOK R_c7_1536.par kR 70867254411996 1831043 gR5419 mR5419 = true := by decide +kernel
theorem kR5531 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5531 = true := by decide +kernel
theorem rR5531 : realOK R_c7_1536.par kR 70867254411996 1817563 gR5531 mR5531 = true := by decide +kernel
theorem kR5532 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5532 = true := by decide +kernel
theorem rR5532 : realOK R_c7_1536.par kR 70867254411996 1817563 gR5532 mR5532 = true := by decide +kernel
theorem kR5533 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5533 = true := by decide +kernel
theorem rR5533 : realOK R_c7_1536.par kR 70867254411996 1817563 gR5533 mR5533 = true := by decide +kernel
theorem kR5583 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5583 = true := by decide +kernel
theorem rR5583 : realOK R_c7_1536.par kR 70867254411996 1810892 gR5583 mR5583 = true := by decide +kernel
theorem kR5648 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5648 = true := by decide +kernel
theorem rR5648 : realOK R_c7_1536.par kR 70867254411996 1804266 gR5648 mR5648 = true := by decide +kernel
theorem kR5704 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5704 = true := by decide +kernel
theorem rR5704 : realOK R_c7_1536.par kR 70867254411996 1797684 gR5704 mR5704 = true := by decide +kernel
theorem kR5705 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5705 = true := by decide +kernel
theorem rR5705 : realOK R_c7_1536.par kR 70867254411996 1797684 gR5705 mR5705 = true := by decide +kernel
theorem kR5706 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5706 = true := by decide +kernel
theorem rR5706 : realOK R_c7_1536.par kR 70867254411996 1797684 gR5706 mR5706 = true := by decide +kernel
theorem kR5772 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5772 = true := by decide +kernel
theorem rR5772 : realOK R_c7_1536.par kR 70867254411996 1791146 gR5772 mR5772 = true := by decide +kernel
theorem kR5773 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5773 = true := by decide +kernel
theorem rR5773 : realOK R_c7_1536.par kR 70867254411996 1791146 gR5773 mR5773 = true := by decide +kernel
theorem kR5774 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR5774 = true := by decide +kernel
theorem rR5774 : realOK R_c7_1536.par kR 70867254411996 1791146 gR5774 mR5774 = true := by decide +kernel
theorem kR6013 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6013 = true := by decide +kernel
theorem rR6013 : realOK R_c7_1536.par kR 70867254411996 1765419 gR6013 mR6013 = true := by decide +kernel
theorem kR6014 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6014 = true := by decide +kernel
theorem rR6014 : realOK R_c7_1536.par kR 70867254411996 1765419 gR6014 mR6014 = true := by decide +kernel
theorem kR6015 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6015 = true := by decide +kernel
theorem rR6015 : realOK R_c7_1536.par kR 70867254411996 1765419 gR6015 mR6015 = true := by decide +kernel
theorem kR6085 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6085 = true := by decide +kernel
theorem rR6085 : realOK R_c7_1536.par kR 70867254411996 1759091 gR6085 mR6085 = true := by decide +kernel
theorem kR6086 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6086 = true := by decide +kernel
theorem rR6086 : realOK R_c7_1536.par kR 70867254411996 1759091 gR6086 mR6086 = true := by decide +kernel
theorem kR6087 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6087 = true := by decide +kernel
theorem rR6087 : realOK R_c7_1536.par kR 70867254411996 1759091 gR6087 mR6087 = true := by decide +kernel
theorem kR6088 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6088 = true := by decide +kernel
theorem rR6088 : realOK R_c7_1536.par kR 70867254411996 1759091 gR6088 mR6088 = true := by decide +kernel
theorem kR6173 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6173 = true := by decide +kernel
theorem rR6173 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6173 mR6173 = true := by decide +kernel
theorem kR6174 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6174 = true := by decide +kernel
theorem rR6174 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6174 mR6174 = true := by decide +kernel
theorem kR6175 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6175 = true := by decide +kernel
theorem rR6175 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6175 mR6175 = true := by decide +kernel
theorem kR6176 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6176 = true := by decide +kernel
theorem rR6176 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6176 mR6176 = true := by decide +kernel
theorem kR6177 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6177 = true := by decide +kernel
theorem rR6177 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6177 mR6177 = true := by decide +kernel
theorem kR6178 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6178 = true := by decide +kernel
theorem rR6178 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6178 mR6178 = true := by decide +kernel
theorem kR6179 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6179 = true := by decide +kernel
theorem rR6179 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6179 mR6179 = true := by decide +kernel
theorem kR6180 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6180 = true := by decide +kernel
theorem rR6180 : realOK R_c7_1536.par kR 70867254411996 1752803 gR6180 mR6180 = true := by decide +kernel
theorem kR6276 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6276 = true := by decide +kernel
theorem rR6276 : realOK R_c7_1536.par kR 70867254411996 1746554 gR6276 mR6276 = true := by decide +kernel
theorem kR6277 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6277 = true := by decide +kernel
theorem rR6277 : realOK R_c7_1536.par kR 70867254411996 1746554 gR6277 mR6277 = true := by decide +kernel
theorem kR6278 : groupOK R_c7_1536.con R_c7_1536.glob R_c7_1536.circ R_c7_1536.xs gR6278 = true := by decide +kernel
theorem rR6278 : realOK R_c7_1536.par kR 70867254411996 1746554 gR6278 mR6278 = true := by decide +kernel

end E99Hoop.PairCert
