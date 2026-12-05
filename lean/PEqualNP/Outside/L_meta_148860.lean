import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148860_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_148860_aux

open PEqualNP.Outside.L_meta_148860_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321848576196302165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
