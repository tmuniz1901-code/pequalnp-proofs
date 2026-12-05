import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148513_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_148513_aux

open PEqualNP.Outside.L_meta_148513_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432371261750439936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
