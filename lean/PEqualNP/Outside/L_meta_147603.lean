import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147603_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_147603_aux

open PEqualNP.Outside.L_meta_147603_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758242991882571535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
