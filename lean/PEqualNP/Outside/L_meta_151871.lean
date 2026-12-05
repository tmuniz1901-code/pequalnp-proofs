import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151871_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_151871_aux

open PEqualNP.Outside.L_meta_151871_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151871 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655114952911093760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
