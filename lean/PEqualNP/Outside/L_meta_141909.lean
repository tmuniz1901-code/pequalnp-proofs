import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141909_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_141909_aux

open PEqualNP.Outside.L_meta_141909_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295014589722044576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
