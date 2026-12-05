import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155220_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_155220_aux

open PEqualNP.Outside.L_meta_155220_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155220 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954904823103616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
