import Lake
open Lake DSL

package «Teorema1170CierreM0Nueve150M5B» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1170CierreM0Nueve150M5B» where
  roots := #[`Teorema1170CierreM0Nueve150M5B, `Teorema1170CierreM0Nueve150M5BVerificado]
