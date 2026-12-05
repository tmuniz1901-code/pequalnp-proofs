import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156797_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_156797_aux

open PEqualNP.Outside.L_meta_156797_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967623884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
