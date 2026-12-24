import E99Hoop.Remaining
import E99Hoop.Cert.Data.Cert_R
import E99Hoop.Cert.Data.Cert_A

/-! # Erdős 99: no hypothesis left

The statement is the pinned one of formal-conjectures, through `type_of%`. The two finite certificates of the waves are checked by the kernel
(`E99Hoop/Cert/Data/`); everything else stands in `E99Hoop.Remaining` and what it imports. -/

namespace E99Hoop

theorem erdos_99_final : type_of% @Erdos99.erdos_99 :=
  erdos_99_of_certificates PairCert.certificate_R PairCert.certificate_A

end E99Hoop
