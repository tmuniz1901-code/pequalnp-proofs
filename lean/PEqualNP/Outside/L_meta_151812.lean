import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151812_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151812_aux

open PEqualNP.Outside.L_meta_151812_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537906892471533567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
