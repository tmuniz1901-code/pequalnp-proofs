import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147791_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_147791_aux

open PEqualNP.Outside.L_meta_147791_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147791 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463633819955440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
