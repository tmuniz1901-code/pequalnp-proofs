import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155874_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_155874_aux

open PEqualNP.Outside.L_meta_155874_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148970478 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
