import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145454_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 2]⟩], 9⟩

end PEqualNP.Outside.L_meta_145454_aux

open PEqualNP.Outside.L_meta_145454_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574286366848065568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
