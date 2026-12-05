import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148654_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_148654_aux

open PEqualNP.Outside.L_meta_148654_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204221895667676661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
