import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151795_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_151795_aux

open PEqualNP.Outside.L_meta_151795_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574286366309089280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
