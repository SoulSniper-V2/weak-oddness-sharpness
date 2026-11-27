import Lake
open Lake DSL

package snarkOddness where

@[default_target]
lean_lib SnarkOddness where

lean_exe bench where
  root := `SnarkOddness.BenchMain
