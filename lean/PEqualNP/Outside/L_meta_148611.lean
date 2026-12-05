import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148611_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_148611_aux

open PEqualNP.Outside.L_meta_148611_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217073501180264448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
