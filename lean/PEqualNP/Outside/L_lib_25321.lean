import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25321 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    ((∀ x, ¬ adjQ x x) ↔ ((∀ u, adj u u = false) ∧ adj a b = false ∧ adj b a = false)) := by
  decide +kernel
