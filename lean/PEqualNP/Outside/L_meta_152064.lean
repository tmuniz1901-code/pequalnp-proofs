import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152064_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_152064_aux

open PEqualNP.Outside.L_meta_152064_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555089642946800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
