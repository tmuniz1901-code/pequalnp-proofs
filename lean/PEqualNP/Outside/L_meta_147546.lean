import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147546_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_147546_aux

open PEqualNP.Outside.L_meta_147546_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12176793295623334140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
