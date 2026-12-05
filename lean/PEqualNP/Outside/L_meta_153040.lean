import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153040_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_153040_aux

open PEqualNP.Outside.L_meta_153040_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857404094175300812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
