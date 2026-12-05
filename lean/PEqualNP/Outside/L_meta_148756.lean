import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148756_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_148756_aux

open PEqualNP.Outside.L_meta_148756_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148756 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313183824347136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
