import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158366_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_158366_aux

open PEqualNP.Outside.L_meta_158366_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083695155873751200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
