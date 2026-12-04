import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_14701 :
  ∀ c : Fin 5 → ZMod 3, (∀ i : Fin 5, c i ≠ c (i + 1)) →
    let S : ZMod 3 := (Finset.univ : Finset (Fin 5)).sum c;
    let Q : ZMod 3 := (Finset.univ : Finset (Fin 5)).sum (fun i => c i * c i);
    S * S + Q = 1 ∧
    (Finset.univ : Finset (Fin 5)).sum (fun i => (c i - c (i + 2)) * (c i - c (i + 2))) = 0 ∧
    (Finset.univ.filter (fun i : Fin 5 => c i ≠ c (i + 2))).card = 3 := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
