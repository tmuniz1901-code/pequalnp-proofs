import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158651_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_158651_aux

open PEqualNP.Outside.L_meta_158651_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158651 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257822334088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
