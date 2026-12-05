import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155922_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 2]⟩], 13⟩

end PEqualNP.Outside.L_meta_155922_aux

open PEqualNP.Outside.L_meta_155922_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640789901312000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
