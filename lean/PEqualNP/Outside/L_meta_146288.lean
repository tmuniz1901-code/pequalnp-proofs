import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146288_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146288_aux

open PEqualNP.Outside.L_meta_146288_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66429108129366220 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
