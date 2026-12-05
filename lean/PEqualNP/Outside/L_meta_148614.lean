import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148614_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_148614_aux

open PEqualNP.Outside.L_meta_148614_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301781149250026748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
