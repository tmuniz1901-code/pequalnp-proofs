import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149116_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149116_aux

open PEqualNP.Outside.L_meta_149116_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715981819887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
