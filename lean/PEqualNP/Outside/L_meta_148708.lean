import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148708_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_148708_aux

open PEqualNP.Outside.L_meta_148708_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148708 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432670105827409868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
