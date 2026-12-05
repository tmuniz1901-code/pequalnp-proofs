import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147590_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_147590_aux

open PEqualNP.Outside.L_meta_147590_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597513158655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
