import E99Hoop.Slim.W6.CertZ

/-! # Erdős 99: no hypothesis left

The statement is the pinned one of formal-conjectures, through `type_of%`. The two finite certificates of the waves for the floor .198 are checked by the kernel
(`E99Hoop/Slim/S04/Dat/`, joined in `E99Hoop/Slim/W6/`); everything else stands in what they import. `S01` to `S18`, `W3` and `W6` in names of files and theorems are the folders of
`E99Hoop/Slim/`. -/

namespace E99Hoop

theorem erdos_99_final : type_of% @Erdos99.erdos_99 := Slim.W6.Z.erdos_99_Z

end E99Hoop
