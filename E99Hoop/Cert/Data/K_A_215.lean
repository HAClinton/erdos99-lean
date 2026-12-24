import E99Hoop.Cert.RealsKernel
import E99Hoop.Cert.Data.L_A_f9_6144
import E99Hoop.Cert.Data.G_A_I00
import E99Hoop.Cert.Data.G_A_I31

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option profiler true

namespace E99Hoop.PairCert

theorem kA219 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA219 = true := by decide +kernel
theorem rA219 : realOK A_f9_6144.par kA 3748746283 2773746 gA219 mA219 = true := by decide +kernel
theorem kA227 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA227 = true := by decide +kernel
theorem rA227 : realOK A_f9_6144.par kA 3748746283 2773483 gA227 mA227 = true := by decide +kernel
theorem kA8780 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8780 = true := by decide +kernel
theorem rA8780 : realOK A_f9_6144.par kA 3748746283 1601812 gA8780 mA8780 = true := by decide +kernel
theorem kA8800 : groupOK A_f9_6144.con A_f9_6144.glob A_f9_6144.circ A_f9_6144.xs gA8800 = true := by decide +kernel
theorem rA8800 : realOK A_f9_6144.par kA 3748746283 1601791 gA8800 mA8800 = true := by decide +kernel

end E99Hoop.PairCert
