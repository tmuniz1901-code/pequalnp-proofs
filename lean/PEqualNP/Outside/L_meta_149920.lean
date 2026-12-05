import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149920_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149920_aux

open PEqualNP.Outside.L_meta_149920_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149920 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217033764193636111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
