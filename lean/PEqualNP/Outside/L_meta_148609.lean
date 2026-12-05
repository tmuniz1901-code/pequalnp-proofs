import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148609_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148609_aux

open PEqualNP.Outside.L_meta_148609_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23180292199701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
