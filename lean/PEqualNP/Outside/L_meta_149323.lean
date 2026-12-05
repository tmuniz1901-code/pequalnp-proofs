import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149323_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_149323_aux

open PEqualNP.Outside.L_meta_149323_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518824149660416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
