import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148787_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148787_aux

open PEqualNP.Outside.L_meta_148787_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (84872975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
