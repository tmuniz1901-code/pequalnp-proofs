import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152383_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152383_aux

open PEqualNP.Outside.L_meta_152383_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818700672434160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
