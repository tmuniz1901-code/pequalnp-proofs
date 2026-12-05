import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148872_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_148872_aux

open PEqualNP.Outside.L_meta_148872_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148872 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816968596846263227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
