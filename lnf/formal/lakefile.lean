import Lake
open Lake DSL

package lnfFormal where

require enumFormal from "../../rfg_enum/formal"

@[default_target]
lean_lib LNF where
  roots := #[`LNF]
