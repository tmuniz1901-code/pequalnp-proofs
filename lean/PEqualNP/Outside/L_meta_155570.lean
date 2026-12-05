import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155570_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_155570_aux

open PEqualNP.Outside.L_meta_155570_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086453772447744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
