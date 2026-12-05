import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152262_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_152262_aux

open PEqualNP.Outside.L_meta_152262_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152262 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057593987596287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
