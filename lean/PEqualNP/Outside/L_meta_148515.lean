import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148515_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_148515_aux

open PEqualNP.Outside.L_meta_148515_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573189839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
