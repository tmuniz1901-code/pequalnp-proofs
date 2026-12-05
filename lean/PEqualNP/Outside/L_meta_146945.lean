import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146945_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_146945_aux

open PEqualNP.Outside.L_meta_146945_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57646074089491660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
