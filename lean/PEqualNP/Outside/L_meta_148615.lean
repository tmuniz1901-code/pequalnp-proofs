import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148615_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_148615_aux

open PEqualNP.Outside.L_meta_148615_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442428082295972000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
