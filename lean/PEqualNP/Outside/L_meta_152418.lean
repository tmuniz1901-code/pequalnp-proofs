import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152418_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152418_aux

open PEqualNP.Outside.L_meta_152418_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3459045985307656191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
