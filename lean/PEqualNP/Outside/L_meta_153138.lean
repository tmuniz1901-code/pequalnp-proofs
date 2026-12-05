import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153138_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_153138_aux

open PEqualNP.Outside.L_meta_153138_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738273725258980829 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
