import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155538_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155538_aux

open PEqualNP.Outside.L_meta_155538_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743051507334997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
