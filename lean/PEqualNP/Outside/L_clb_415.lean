import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_415 :
  Nat.Prime (2 ^ 61 - 1) := by
  exact lucas_lehmer_sufficiency 61 (by norm_num) (by norm_num)
