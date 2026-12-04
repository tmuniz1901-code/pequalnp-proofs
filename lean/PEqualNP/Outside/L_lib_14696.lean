import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14696 :
  let eqI : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (1 : ℤ) else 0;
  ∀ c : Fin 4 → ZMod 3, c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 3 →
    (1 - eqI (c 0) (c 2)) * (1 - eqI (c 1) (c 3)) = eqI (c 0) (c 3) ∧
    eqI (c 0) (c 3) + eqI (c 0) (c 2) + eqI (c 1) (c 3) = 1 + eqI (c 0) (c 2) * eqI (c 1) (c 3) ∧
    1 ≤ eqI (c 0) (c 3) + eqI (c 0) (c 2) + eqI (c 1) (c 3) ∧
    eqI (c 0) (c 3) + eqI (c 0) (c 2) + eqI (c 1) (c 3) ≤ 2 := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
