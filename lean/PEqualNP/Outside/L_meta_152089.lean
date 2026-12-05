import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152089_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_152089_aux

open PEqualNP.Outside.L_meta_152089_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262803370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
