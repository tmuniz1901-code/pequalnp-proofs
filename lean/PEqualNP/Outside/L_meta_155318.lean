import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155318_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_155318_aux

open PEqualNP.Outside.L_meta_155318_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155318 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361644792558384115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
