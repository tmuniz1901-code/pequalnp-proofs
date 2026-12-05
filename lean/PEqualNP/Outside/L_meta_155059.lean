import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155059_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_155059_aux

open PEqualNP.Outside.L_meta_155059_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157374551769740275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
