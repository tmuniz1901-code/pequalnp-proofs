import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155690_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155690_aux

open PEqualNP.Outside.L_meta_155690_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554723717344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
