import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148798_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_148798_aux

open PEqualNP.Outside.L_meta_148798_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148798 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (244087286420991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
