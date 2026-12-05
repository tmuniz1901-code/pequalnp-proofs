import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147966_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_147966_aux

open PEqualNP.Outside.L_meta_147966_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431296015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
