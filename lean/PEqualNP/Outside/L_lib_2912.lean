import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_2912 :
  ∀ m k : ℕ, 4 ≤ k → k+3 ≤ m →
    let K := {ij : Fin m × Fin m // ij.1 < ij.2}
    let left : Fin 8 → Fin 5 := ![0,0,0,0,1,2,3,4]
    let right : Fin 8 → Fin 5 := ![1,2,3,4,2,3,4,1]
    ∀ label : Fin 8 ↪ K, ∃ S : Finset (Fin m), S.card = k ∧
      ¬ ∃ col : Fin 5 → Fin 3, ∀ i : Fin 8,
        col (left i) = col (right i) ↔
          (label i).val.1 ∈ S ∧ (label i).val.2 ∈ S := by
  decide +kernel
