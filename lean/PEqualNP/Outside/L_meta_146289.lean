import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146289_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_146289_aux

open PEqualNP.Outside.L_meta_146289_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497853135727513166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
