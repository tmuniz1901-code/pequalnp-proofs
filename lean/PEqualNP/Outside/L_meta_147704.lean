import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147704_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_147704_aux

open PEqualNP.Outside.L_meta_147704_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147704 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180406604058077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
