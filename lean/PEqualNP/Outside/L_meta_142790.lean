import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142790_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_142790_aux

open PEqualNP.Outside.L_meta_142790_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349690915291135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
