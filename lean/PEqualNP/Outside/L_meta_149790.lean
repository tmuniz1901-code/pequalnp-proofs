import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149790_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_149790_aux

open PEqualNP.Outside.L_meta_149790_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1035087118320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
