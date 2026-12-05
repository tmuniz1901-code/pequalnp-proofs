import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153152_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153152_aux

open PEqualNP.Outside.L_meta_153152_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2097865015538081245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
