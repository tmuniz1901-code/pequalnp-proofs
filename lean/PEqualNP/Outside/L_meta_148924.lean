import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148924_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148924_aux

open PEqualNP.Outside.L_meta_148924_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316420156293119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
