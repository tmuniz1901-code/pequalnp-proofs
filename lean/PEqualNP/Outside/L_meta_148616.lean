import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148616_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_148616_aux

open PEqualNP.Outside.L_meta_148616_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743781651775283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
