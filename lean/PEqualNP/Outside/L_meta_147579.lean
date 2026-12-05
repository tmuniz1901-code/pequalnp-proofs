import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147579_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147579_aux

open PEqualNP.Outside.L_meta_147579_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446594540128139263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
