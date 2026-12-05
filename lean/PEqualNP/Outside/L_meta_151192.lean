import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151192_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_151192_aux

open PEqualNP.Outside.L_meta_151192_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388612815112392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
