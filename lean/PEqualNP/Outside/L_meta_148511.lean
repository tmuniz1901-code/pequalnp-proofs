import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148511_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_148511_aux

open PEqualNP.Outside.L_meta_148511_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361643688785277682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
