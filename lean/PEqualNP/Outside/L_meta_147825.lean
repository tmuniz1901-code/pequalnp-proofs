import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147825_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_147825_aux

open PEqualNP.Outside.L_meta_147825_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375812375283761151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
