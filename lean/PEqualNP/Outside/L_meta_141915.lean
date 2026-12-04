import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141915_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_141915_aux

open PEqualNP.Outside.L_meta_141915_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178197248630751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
