import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145466_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_145466_aux

open PEqualNP.Outside.L_meta_145466_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18254775210363649108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
