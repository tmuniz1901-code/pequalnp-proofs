import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148710_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_148710_aux

open PEqualNP.Outside.L_meta_148710_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361642580650029552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
