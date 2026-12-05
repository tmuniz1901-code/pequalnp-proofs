import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155478_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_155478_aux

open PEqualNP.Outside.L_meta_155478_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446678107306836992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
