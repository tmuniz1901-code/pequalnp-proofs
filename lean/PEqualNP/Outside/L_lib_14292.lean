import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14292 :
  ∀ c : Fin 8 → ZMod 3,
    c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 7 →
    c 0 ≠ c 3 → c 3 ≠ c 4 → c 4 ≠ c 7 →
    c 0 ≠ c 5 → c 5 ≠ c 6 → c 6 ≠ c 7 →
    c 0 = c 7 →
    c 0 + c 1 + c 2 = 0 ∧
    c 1 + c 2 = c 3 + c 4 ∧ c 3 + c 4 = c 5 + c 6 ∧
    ((c 3 = c 1 ∧ c 4 = c 2) ∨ (c 3 = c 2 ∧ c 4 = c 1)) ∧
    ((c 1 = c 3 ∧ c 2 = c 4) ∨ (c 3 = c 5 ∧ c 4 = c 6) ∨ (c 1 = c 5 ∧ c 2 = c 6)) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
