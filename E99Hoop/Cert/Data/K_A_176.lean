import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8797 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8797 = true := by decide +kernel
theorem rA8797 : realOK A_f8_3072.par kA 59076837349 1601791 gA8797 mA8797 = true := by decide +kernel
theorem kA8798 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8798 = true := by decide +kernel
theorem rA8798 : realOK A_f8_3072.par kA 59076837349 1601791 gA8798 mA8798 = true := by decide +kernel
theorem kA8799 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8799 = true := by decide +kernel
theorem rA8799 : realOK A_f8_3072.par kA 59076837349 1601791 gA8799 mA8799 = true := by decide +kernel
theorem kA8809 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8809 = true := by decide +kernel
theorem rA8809 : realOK A_f8_3072.par kA 59076837349 1601781 gA8809 mA8809 = true := by decide +kernel
theorem kA8810 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8810 = true := by decide +kernel
theorem rA8810 : realOK A_f8_3072.par kA 59076837349 1601781 gA8810 mA8810 = true := by decide +kernel
theorem kA8816 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8816 = true := by decide +kernel
theorem rA8816 : realOK A_f8_3072.par kA 59076837349 1601770 gA8816 mA8816 = true := by decide +kernel
theorem kA8817 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8817 = true := by decide +kernel
theorem rA8817 : realOK A_f8_3072.par kA 59076837349 1601770 gA8817 mA8817 = true := by decide +kernel
theorem kA8818 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8818 = true := by decide +kernel
theorem rA8818 : realOK A_f8_3072.par kA 59076837349 1601770 gA8818 mA8818 = true := by decide +kernel
theorem kA8819 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8819 = true := by decide +kernel
theorem rA8819 : realOK A_f8_3072.par kA 59076837349 1601770 gA8819 mA8819 = true := by decide +kernel

end E99Hoop.PairCert
