import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149204_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149204_aux

open PEqualNP.Outside.L_meta_149204_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149204 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085366410953097200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
