import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148897_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_148897_aux

open PEqualNP.Outside.L_meta_148897_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
