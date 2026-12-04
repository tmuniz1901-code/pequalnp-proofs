import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145952_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_145952_aux

open PEqualNP.Outside.L_meta_145952_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145952 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465562006482059264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
