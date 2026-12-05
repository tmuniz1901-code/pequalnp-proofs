import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147732_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_147732_aux

open PEqualNP.Outside.L_meta_147732_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829381902600362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
