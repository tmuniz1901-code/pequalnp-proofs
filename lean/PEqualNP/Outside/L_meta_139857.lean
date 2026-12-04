import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139857_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_139857_aux

open PEqualNP.Outside.L_meta_139857_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973779589745732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
