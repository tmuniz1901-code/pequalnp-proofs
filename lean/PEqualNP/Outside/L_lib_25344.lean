import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25344 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c' : Fin n → Fin k),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    (∀ x y, adjQ x y → c' x ≠ c' y) →
    ((∀ u v, adj u v = true → c' (q u) ≠ c' (q v)) ∧ c' (q a) = c' (q b)) := by
  decide +kernel
