import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149787_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_149787_aux

open PEqualNP.Outside.L_meta_149787_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383550970538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
