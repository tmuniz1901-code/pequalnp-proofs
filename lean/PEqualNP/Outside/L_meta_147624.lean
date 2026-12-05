import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147624_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_147624_aux

open PEqualNP.Outside.L_meta_147624_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987944374711607295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
