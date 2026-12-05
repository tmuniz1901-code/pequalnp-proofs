import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151070_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_151070_aux

open PEqualNP.Outside.L_meta_151070_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11538222245862178816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
