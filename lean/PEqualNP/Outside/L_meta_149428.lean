import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149428_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149428_aux

open PEqualNP.Outside.L_meta_149428_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361888511311589295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
