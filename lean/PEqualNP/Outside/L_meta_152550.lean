import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152550_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_152550_aux

open PEqualNP.Outside.L_meta_152550_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565420317388046336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
