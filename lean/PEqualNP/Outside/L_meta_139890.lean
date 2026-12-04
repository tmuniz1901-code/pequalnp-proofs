import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139890_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139890_aux

open PEqualNP.Outside.L_meta_139890_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10127694840952835276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
