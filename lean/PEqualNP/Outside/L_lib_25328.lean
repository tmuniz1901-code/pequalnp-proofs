import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25328 :
  ∀ (n : ℕ) (p : Fin n → Fin n) (a b : Fin n),
    (∀ u, p (p u) = p u) →
    let p2 : Fin n → Fin n := fun u => if p u = p b then p a else p u
    ((∀ u, p2 (p2 u) = p2 u) ∧ p2 a = p2 b) := by
  decide +kernel
