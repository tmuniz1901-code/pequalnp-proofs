import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149316_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_149316_aux

open PEqualNP.Outside.L_meta_149316_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277721088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
