import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14287 :
  ∀ k1 k2 a b w : ZMod 3,
    2 * k1 - (2 * k1 - a) = a ∧
    (2 * k1 - a = a ↔ a = k1) ∧
    (a ≠ k1 → 2 * k1 - a ≠ k1 ∧ 2 * k1 - a ≠ a) ∧
    (k2 - k1 = -w → (2 * k2 - b) - (2 * k1 - a) + w = -(b - a + w)) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
