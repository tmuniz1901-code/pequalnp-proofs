import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148338_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_148338_aux

open PEqualNP.Outside.L_meta_148338_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705894340329471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
