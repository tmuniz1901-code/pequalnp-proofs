import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151847_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_151847_aux

open PEqualNP.Outside.L_meta_151847_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829381900388552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
