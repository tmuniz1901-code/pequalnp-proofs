import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153532_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_153532_aux

open PEqualNP.Outside.L_meta_153532_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68962425856065535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
