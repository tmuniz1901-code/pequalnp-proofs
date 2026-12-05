import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155348_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_155348_aux

open PEqualNP.Outside.L_meta_155348_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441864445399312896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
