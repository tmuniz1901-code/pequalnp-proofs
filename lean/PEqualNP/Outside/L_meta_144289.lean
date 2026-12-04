import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144289_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_144289_aux

open PEqualNP.Outside.L_meta_144289_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519143629599610133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
