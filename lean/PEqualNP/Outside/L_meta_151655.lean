import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151655_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151655_aux

open PEqualNP.Outside.L_meta_151655_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67554200584716336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
