import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148201_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_148201_aux

open PEqualNP.Outside.L_meta_148201_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148201 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107379211370496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
