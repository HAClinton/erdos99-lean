import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA8863 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8863 = true := by decide +kernel
theorem rA8863 : realOK A_f8_3072.par kA 59076837349 1601749 gA8863 mA8863 = true := by decide +kernel
theorem kA8865 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8865 = true := by decide +kernel
theorem rA8865 : realOK A_f8_3072.par kA 59076837349 1601746 gA8865 mA8865 = true := by decide +kernel
theorem kA8866 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8866 = true := by decide +kernel
theorem rA8866 : realOK A_f8_3072.par kA 59076837349 1601746 gA8866 mA8866 = true := by decide +kernel
theorem kA8867 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8867 = true := by decide +kernel
theorem rA8867 : realOK A_f8_3072.par kA 59076837349 1601746 gA8867 mA8867 = true := by decide +kernel
theorem kA8868 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8868 = true := by decide +kernel
theorem rA8868 : realOK A_f8_3072.par kA 59076837349 1601746 gA8868 mA8868 = true := by decide +kernel
theorem kA8869 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8869 = true := by decide +kernel
theorem rA8869 : realOK A_f8_3072.par kA 59076837349 1601746 gA8869 mA8869 = true := by decide +kernel
theorem kA8870 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8870 = true := by decide +kernel
theorem rA8870 : realOK A_f8_3072.par kA 59076837349 1601746 gA8870 mA8870 = true := by decide +kernel
theorem kA8871 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8871 = true := by decide +kernel
theorem rA8871 : realOK A_f8_3072.par kA 59076837349 1601744 gA8871 mA8871 = true := by decide +kernel
theorem kA8872 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8872 = true := by decide +kernel
theorem rA8872 : realOK A_f8_3072.par kA 59076837349 1601744 gA8872 mA8872 = true := by decide +kernel

end E99Hoop.PairCert
