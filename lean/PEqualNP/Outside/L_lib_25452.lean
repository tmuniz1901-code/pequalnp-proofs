import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25452 :
  ∀ p q r s : ℤ, p * s - q * r ≠ 0 →
    ((∃ col : ℤ → ℤ → Fin 3,
        (∀ x y : ℤ, col (x + 1) y ≠ col x y ∧ col x (y + 1) ≠ col x y) ∧
        (∀ x y : ℤ, col (x + p) (y + q) = col x y ∧ col (x + r) (y + s) = col x y)) ↔
      ∃ w1 w2 : ℤ, w1 % 3 = 0 ∧ w2 % 3 = 0 ∧
        (w1 - (p + q)) % 2 = 0 ∧ (w2 - (r + s)) % 2 = 0 ∧
        |w1 * s - w2 * q| ≤ |p * s - q * r| ∧ |w2 * p - w1 * r| ≤ |p * s - q * r|) := by
  decide +kernel
