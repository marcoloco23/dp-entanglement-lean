import Mathlib.Tactic.NormNum.Basic

/-! Smoke test: the toolchain and the mathematics library load. -/
example : (2 : ℕ) + 2 = 4 := by norm_num
