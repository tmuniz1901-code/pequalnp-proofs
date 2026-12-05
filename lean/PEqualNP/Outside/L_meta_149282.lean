import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149282_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_149282_aux

open PEqualNP.Outside.L_meta_149282_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252886178957295375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
