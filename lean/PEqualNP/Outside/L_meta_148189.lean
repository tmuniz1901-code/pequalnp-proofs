import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148189_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_148189_aux

open PEqualNP.Outside.L_meta_148189_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71780512812761088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
