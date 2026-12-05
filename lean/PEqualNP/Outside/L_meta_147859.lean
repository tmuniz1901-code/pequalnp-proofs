import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147859_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147859_aux

open PEqualNP.Outside.L_meta_147859_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432345561375440895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
