import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155505_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155505_aux

open PEqualNP.Outside.L_meta_155505_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745644669090608123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
