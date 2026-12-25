import E99Hoop.Slim.W6.CertL

/-! # Erdős 99: no hypothesis left

The statement is the pinned one of formal-conjectures, through `type_of%`. The two finite certificates of the waves for the floor .198 are checked by the kernel
(`E99Hoop/Slim/S04/Dat/`, `E99Hoop/Slim/W6/Tip/` and `E99Hoop/Slim/W6/Fast/`, joined in `E99Hoop/Slim/W6/`); everything else stands in what they import. `S01`, `S02` and so on, `W3` to `W6` in names
of files and theorems are the folders of `E99Hoop/Slim/`. -/

namespace E99Hoop

theorem erdos_99_final : type_of% @Erdos99.erdos_99 := Slim.W6.L.erdos_99_L

end E99Hoop
