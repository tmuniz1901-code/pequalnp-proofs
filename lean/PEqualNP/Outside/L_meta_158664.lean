import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158664_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_158664_aux

open PEqualNP.Outside.L_meta_158664_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519145120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
