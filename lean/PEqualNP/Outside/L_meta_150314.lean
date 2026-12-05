import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150314_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_150314_aux

open PEqualNP.Outside.L_meta_150314_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414584330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
