import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149200_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_149200_aux

open PEqualNP.Outside.L_meta_149200_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149200 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361695345173790720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
