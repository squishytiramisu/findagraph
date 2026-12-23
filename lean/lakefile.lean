import Lake
open Lake DSL

package findagraph where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib Findagraph where
  srcDir := "."
