import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152812_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_152812_aux

open PEqualNP.Outside.L_meta_152812_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612318143357474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
