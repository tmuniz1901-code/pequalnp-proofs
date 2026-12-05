import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148812_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_148812_aux

open PEqualNP.Outside.L_meta_148812_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170083281239978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
