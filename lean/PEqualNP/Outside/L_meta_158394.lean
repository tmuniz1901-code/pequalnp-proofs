import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158394_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_158394_aux

open PEqualNP.Outside.L_meta_158394_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442296759426233136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
