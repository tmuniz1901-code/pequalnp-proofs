import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140025_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140025_aux

open PEqualNP.Outside.L_meta_140025_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (42949672970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
