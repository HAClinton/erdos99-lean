import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I00

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA284 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA284 = true := by decide +kernel
theorem rA284 : realOK A_f8_3072.par kA 59076837349 2771643 gA284 mA284 = true := by decide +kernel
theorem kA292 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA292 = true := by decide +kernel
theorem rA292 : realOK A_f8_3072.par kA 59076837349 2771118 gA292 mA292 = true := by decide +kernel
theorem kA296 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA296 = true := by decide +kernel
theorem rA296 : realOK A_f8_3072.par kA 59076837349 2770593 gA296 mA296 = true := by decide +kernel
theorem kA325 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA325 = true := by decide +kernel
theorem rA325 : realOK A_f8_3072.par kA 59076837349 2770068 gA325 mA325 = true := by decide +kernel
theorem kA333 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA333 = true := by decide +kernel
theorem rA333 : realOK A_f8_3072.par kA 59076837349 2769020 gA333 mA333 = true := by decide +kernel
theorem kA345 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA345 = true := by decide +kernel
theorem rA345 : realOK A_f8_3072.par kA 59076837349 2767972 gA345 mA345 = true := by decide +kernel
theorem kA610 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA610 = true := by decide +kernel
theorem rA610 : realOK A_f8_3072.par kA 59076837349 2755471 gA610 mA610 = true := by decide +kernel
theorem kA698 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA698 = true := by decide +kernel
theorem rA698 : realOK A_f8_3072.par kA 59076837349 2745155 gA698 mA698 = true := by decide +kernel
theorem kA702 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA702 = true := by decide +kernel
theorem rA702 : realOK A_f8_3072.par kA 59076837349 2743103 gA702 mA702 = true := by decide +kernel

end E99Hoop.PairCert
