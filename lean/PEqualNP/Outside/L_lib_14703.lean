import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14703 :
  ∀ c : Fin 5 → ZMod 3, (∀ i : Fin 5, c i ≠ c (i + 1)) →
    let cnt : ZMod 3 → ℕ := fun k => (Finset.univ.filter (fun i : Fin 5 => c i = k)).card;
    let S : ZMod 3 := (Finset.univ : Finset (Fin 5)).sum c;
    (∀ k : ZMod 3, cnt k = 1 ∨ cnt k = 2) ∧
    cnt (-S) = 1 ∧
    (∀ k : ZMod 3, cnt k = 1 ↔ k = -S) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
