import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25326 :
  ∀ (n k : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b : Fin n) (col : Fin n → Fin k),
    (∀ u v, D u v = true → col (p u) ≠ col (p v)) → col (p a) = col (p b) →
    ∀ u v, D u v = true →
      col (if p u = p b then p a else p u) ≠ col (if p v = p b then p a else p v) := by
  decide +kernel
