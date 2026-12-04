import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145443_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_145443_aux

open PEqualNP.Outside.L_meta_145443_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11791448172606497699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
