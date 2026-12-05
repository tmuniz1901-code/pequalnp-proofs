import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148383_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_148383_aux

open PEqualNP.Outside.L_meta_148383_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384218033403790404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
