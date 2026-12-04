import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139861_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_139861_aux

open PEqualNP.Outside.L_meta_139861_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211930866303168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
