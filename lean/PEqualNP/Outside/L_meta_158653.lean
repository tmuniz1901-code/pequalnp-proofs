import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158653_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_158653_aux

open PEqualNP.Outside.L_meta_158653_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424269054 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
