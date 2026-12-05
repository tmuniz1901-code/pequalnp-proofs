import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147681_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147681_aux

open PEqualNP.Outside.L_meta_147681_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776806272696320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
