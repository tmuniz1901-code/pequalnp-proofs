import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147613_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_147613_aux

open PEqualNP.Outside.L_meta_147613_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073457889520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
