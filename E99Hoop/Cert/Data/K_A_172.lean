import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_F01
import E99Hoop.Cert.Data.G_A_F07
import E99Hoop.Cert.Data.G_A_F16
import E99Hoop.Cert.Data.G_A_F22
import E99Hoop.Cert.Data.G_A_I00
import E99Hoop.Cert.Data.G_A_I09
import E99Hoop.Cert.Data.G_A_I17
import E99Hoop.Cert.Data.G_A_I26
import E99Hoop.Cert.Data.G_A_I27

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA829 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA829 = true := by decide +kernel
theorem rA829 : realOK A_f8_3072.par kA 59076837349 2741054 gA829 mA829 = true := by decide +kernel
theorem kA846 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA846 = true := by decide +kernel
theorem rA846 : realOK A_f8_3072.par kA 59076837349 2736968 gA846 mA846 = true := by decide +kernel
theorem kA989 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA989 = true := by decide +kernel
theorem rA989 : realOK A_f8_3072.par kA 59076837349 2722778 gA989 mA989 = true := by decide +kernel
theorem kA1139 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA1139 = true := by decide +kernel
theorem rA1139 : realOK A_f8_3072.par kA 59076837349 2708761 gA1139 mA1139 = true := by decide +kernel
theorem kA2844 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA2844 = true := by decide +kernel
theorem rA2844 : realOK A_f8_3072.par kA 59076837349 2380392 gA2844 mA2844 = true := by decide +kernel
theorem kA3222 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA3222 = true := by decide +kernel
theorem rA3222 : realOK A_f8_3072.par kA 59076837349 2279366 gA3222 mA3222 = true := by decide +kernel
theorem kA4160 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA4160 = true := by decide +kernel
theorem rA4160 : realOK A_f8_3072.par kA 59076837349 2025695 gA4160 mA4160 = true := by decide +kernel
theorem kA4382 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA4382 = true := by decide +kernel
theorem rA4382 : realOK A_f8_3072.par kA 59076837349 1969348 gA4382 mA4382 = true := by decide +kernel
theorem kA5130 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA5130 = true := by decide +kernel
theorem rA5130 : realOK A_f8_3072.par kA 59076837349 1844712 gA5130 mA5130 = true := by decide +kernel
theorem kA6180 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA6180 = true := by decide +kernel
theorem rA6180 : realOK A_f8_3072.par kA 59076837349 1721944 gA6180 mA6180 = true := by decide +kernel
theorem kA6327 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA6327 = true := by decide +kernel
theorem rA6327 : realOK A_f8_3072.par kA 59076837349 1709863 gA6327 mA6327 = true := by decide +kernel
theorem kA6414 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA6414 = true := by decide +kernel
theorem rA6414 : realOK A_f8_3072.par kA 59076837349 1703876 gA6414 mA6414 = true := by decide +kernel

end E99Hoop.PairCert
