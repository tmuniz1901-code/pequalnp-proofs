import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145975_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_145975_aux

open PEqualNP.Outside.L_meta_145975_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145975 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160126684991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
