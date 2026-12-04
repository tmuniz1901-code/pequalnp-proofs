import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145429_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_145429_aux

open PEqualNP.Outside.L_meta_145429_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (60709362743095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
