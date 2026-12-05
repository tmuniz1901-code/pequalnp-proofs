import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158398_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_158398_aux

open PEqualNP.Outside.L_meta_158398_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916203375530933488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
