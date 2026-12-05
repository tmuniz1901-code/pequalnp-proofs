import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151249_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_151249_aux

open PEqualNP.Outside.L_meta_151249_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792364149779005525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
