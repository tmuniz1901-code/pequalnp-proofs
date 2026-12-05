import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155473_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155473_aux

open PEqualNP.Outside.L_meta_155473_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850567408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
