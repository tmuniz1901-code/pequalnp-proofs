import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158418_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_158418_aux

open PEqualNP.Outside.L_meta_158418_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7726646169359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
