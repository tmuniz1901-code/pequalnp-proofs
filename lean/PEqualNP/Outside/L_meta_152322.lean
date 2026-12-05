import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152322_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152322_aux

open PEqualNP.Outside.L_meta_152322_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336333669563050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
