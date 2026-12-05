import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153309_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_153309_aux

open PEqualNP.Outside.L_meta_153309_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423759151232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
