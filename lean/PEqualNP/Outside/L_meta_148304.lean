import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148304_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148304_aux

open PEqualNP.Outside.L_meta_148304_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (61695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
