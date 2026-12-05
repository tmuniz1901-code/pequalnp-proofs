import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152372_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_152372_aux

open PEqualNP.Outside.L_meta_152372_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377781652148453375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
