import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149359_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149359_aux

open PEqualNP.Outside.L_meta_149359_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4995993186629670229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
