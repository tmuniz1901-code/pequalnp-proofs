import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150992_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_150992_aux

open PEqualNP.Outside.L_meta_150992_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150992 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4991470822290179140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
