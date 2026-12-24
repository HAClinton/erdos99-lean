import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f8_3072
import E99Hoop.Cert.Data.G_A_F30
import E99Hoop.Cert.Data.G_A_I27
import E99Hoop.Cert.Data.G_A_I29
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA6506 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA6506 = true := by decide +kernel
theorem rA6506 : realOK A_f8_3072.par kA 59076837349 1697925 gA6506 mA6506 = true := by decide +kernel
theorem kA7200 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA7200 = true := by decide +kernel
theorem rA7200 : realOK A_f8_3072.par kA 59076837349 1648702 gA7200 mA7200 = true := by decide +kernel
theorem kA7256 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA7256 = true := by decide +kernel
theorem rA7256 : realOK A_f8_3072.par kA 59076837349 1645880 gA7256 mA7256 = true := by decide +kernel
theorem kA7798 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA7798 = true := by decide +kernel
theorem rA7798 : realOK A_f8_3072.par kA 59076837349 1619439 gA7798 mA7798 = true := by decide +kernel
theorem kA8121 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8121 = true := by decide +kernel
theorem rA8121 : realOK A_f8_3072.par kA 59076837349 1610546 gA8121 mA8121 = true := by decide +kernel
theorem kA8237 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8237 = true := by decide +kernel
theorem rA8237 : realOK A_f8_3072.par kA 59076837349 1608505 gA8237 mA8237 = true := by decide +kernel
theorem kA8313 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8313 = true := by decide +kernel
theorem rA8313 : realOK A_f8_3072.par kA 59076837349 1606806 gA8313 mA8313 = true := by decide +kernel
theorem kA8381 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8381 = true := by decide +kernel
theorem rA8381 : realOK A_f8_3072.par kA 59076837349 1605789 gA8381 mA8381 = true := by decide +kernel
theorem kA8424 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8424 = true := by decide +kernel
theorem rA8424 : realOK A_f8_3072.par kA 59076837349 1605111 gA8424 mA8424 = true := by decide +kernel
theorem kA8468 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8468 = true := by decide +kernel
theorem rA8468 : realOK A_f8_3072.par kA 59076837349 1604433 gA8468 mA8468 = true := by decide +kernel
theorem kA8535 : groupOK A_f8_3072.con A_f8_3072.glob A_f8_3072.circ A_f8_3072.xs gA8535 = true := by decide +kernel
theorem rA8535 : realOK A_f8_3072.par kA 59076837349 1603418 gA8535 mA8535 = true := by decide +kernel

end E99Hoop.PairCert
