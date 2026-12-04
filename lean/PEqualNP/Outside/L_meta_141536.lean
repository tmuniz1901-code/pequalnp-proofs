import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141536_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_141536_aux

open PEqualNP.Outside.L_meta_141536_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13892478953765732352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
