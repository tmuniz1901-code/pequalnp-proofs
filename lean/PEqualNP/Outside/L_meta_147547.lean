import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147547_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_147547_aux

open PEqualNP.Outside.L_meta_147547_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414945792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
