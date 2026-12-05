import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152286_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [5]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152286_aux

open PEqualNP.Outside.L_meta_152286_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070773538815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
