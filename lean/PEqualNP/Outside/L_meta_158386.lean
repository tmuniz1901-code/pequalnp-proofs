import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158386_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_158386_aux

open PEqualNP.Outside.L_meta_158386_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650263033872384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
