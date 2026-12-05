import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147678_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_147678_aux

open PEqualNP.Outside.L_meta_147678_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147678 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18215934592806813696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
