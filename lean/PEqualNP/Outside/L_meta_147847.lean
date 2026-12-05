import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147847_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_147847_aux

open PEqualNP.Outside.L_meta_147847_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398610757464162048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
