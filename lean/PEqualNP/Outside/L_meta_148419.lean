import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148419_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_148419_aux

open PEqualNP.Outside.L_meta_148419_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630851682268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
