import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149239_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_149239_aux

open PEqualNP.Outside.L_meta_149239_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119077929130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
