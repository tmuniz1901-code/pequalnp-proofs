import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158616_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_158616_aux

open PEqualNP.Outside.L_meta_158616_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472114098175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
