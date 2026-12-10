import Lake
open Lake DSL

package «max2lh_1local» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «Max2Lh1Local» where
  roots := #[`Max2Lh1Local]
