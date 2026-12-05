import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148824_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148824_aux

open PEqualNP.Outside.L_meta_148824_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148824 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948897016291516247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
