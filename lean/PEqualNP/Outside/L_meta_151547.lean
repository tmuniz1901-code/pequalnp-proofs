import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151547_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_151547_aux

open PEqualNP.Outside.L_meta_151547_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451549681451007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
