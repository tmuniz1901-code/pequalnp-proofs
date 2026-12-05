import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152260_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_152260_aux

open PEqualNP.Outside.L_meta_152260_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321473638430670848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
