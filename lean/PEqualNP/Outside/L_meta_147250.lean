import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147250_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147250_aux

open PEqualNP.Outside.L_meta_147250_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999652893687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
