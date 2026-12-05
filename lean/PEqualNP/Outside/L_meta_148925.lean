import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148925_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_148925_aux

open PEqualNP.Outside.L_meta_148925_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971692513657028608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
