import Lake
open Lake DSL

package «biquadratic-sos» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «BiquadraticSOS» where
  roots := #[`BiquadraticSOS]
