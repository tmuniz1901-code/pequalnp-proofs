import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148963_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_148963_aux

open PEqualNP.Outside.L_meta_148963_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070682036797610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
