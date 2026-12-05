import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155337_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_155337_aux

open PEqualNP.Outside.L_meta_155337_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641408376602624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
