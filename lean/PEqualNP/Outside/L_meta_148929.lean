import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148929_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_148929_aux

open PEqualNP.Outside.L_meta_148929_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940361798691125248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
