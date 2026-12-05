import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148082_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148082_aux

open PEqualNP.Outside.L_meta_148082_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361789168987493717 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
