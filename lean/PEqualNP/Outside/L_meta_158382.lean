import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158382_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_158382_aux

open PEqualNP.Outside.L_meta_158382_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285961072866787456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
