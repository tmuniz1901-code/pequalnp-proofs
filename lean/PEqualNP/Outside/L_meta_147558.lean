import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147558_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_147558_aux

open PEqualNP.Outside.L_meta_147558_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588498421838064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
