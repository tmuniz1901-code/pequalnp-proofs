import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147836_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_147836_aux

open PEqualNP.Outside.L_meta_147836_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229445395933363452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
