import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149181_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_149181_aux

open PEqualNP.Outside.L_meta_149181_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149181 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610622975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
