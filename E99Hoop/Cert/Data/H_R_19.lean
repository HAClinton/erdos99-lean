import E99Hoop.Cert.Data.B_R_f9_3072
import E99Hoop.Cert.Data.B_R_f9_6144
import E99Hoop.Cert.Data.K_R_228
import E99Hoop.Cert.Data.K_R_229

set_option maxRecDepth 100000

namespace E99Hoop.PairCert

theorem hR1104 : ∀ s ∈ shs gR1104 mR1104, s.Holds (tableR.map IntWave.toCoef) constR := R_f9_3072.hold kR1104 rR1104
theorem hR8289 : ∀ s ∈ shs gR8289 mR8289, s.Holds (tableR.map IntWave.toCoef) constR := R_f9_3072.hold kR8289 rR8289
theorem hR8290 : ∀ s ∈ shs gR8290 mR8290, s.Holds (tableR.map IntWave.toCoef) constR := R_f9_3072.hold kR8290 rR8290
theorem hR9029 : ∀ s ∈ shs gR9029 mR9029, s.Holds (tableR.map IntWave.toCoef) constR := R_f9_3072.hold kR9029 rR9029
theorem hR9703 : ∀ s ∈ shs gR9703 mR9703, s.Holds (tableR.map IntWave.toCoef) constR := R_f9_3072.hold kR9703 rR9703
theorem hR554 : ∀ s ∈ shs gR554 mR554, s.Holds (tableR.map IntWave.toCoef) constR := R_f9_6144.hold kR554 rR554

end E99Hoop.PairCert
