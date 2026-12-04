import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145830_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_145830_aux

open PEqualNP.Outside.L_meta_145830_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888798814208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
