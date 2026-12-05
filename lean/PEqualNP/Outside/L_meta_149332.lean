import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149332_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_149332_aux

open PEqualNP.Outside.L_meta_149332_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743730112167935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
