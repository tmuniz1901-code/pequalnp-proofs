import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139355_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139355_aux

open PEqualNP.Outside.L_meta_139355_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420002855699152640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
