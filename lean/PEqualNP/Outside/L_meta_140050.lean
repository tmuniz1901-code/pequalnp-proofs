import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140050_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_140050_aux

open PEqualNP.Outside.L_meta_140050_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467963923993233544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
