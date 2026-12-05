import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148819_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_148819_aux

open PEqualNP.Outside.L_meta_148819_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757324890223447244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
