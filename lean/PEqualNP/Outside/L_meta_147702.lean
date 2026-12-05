import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147702_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147702_aux

open PEqualNP.Outside.L_meta_147702_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374463285203525471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
