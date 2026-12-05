import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148179_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148179_aux

open PEqualNP.Outside.L_meta_148179_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316969970097193164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
