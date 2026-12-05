import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151366_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 2]⟩], 13⟩

end PEqualNP.Outside.L_meta_151366_aux

open PEqualNP.Outside.L_meta_151366_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17356872963887988736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
