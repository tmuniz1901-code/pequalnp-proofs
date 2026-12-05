import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149042_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149042_aux

open PEqualNP.Outside.L_meta_149042_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446683363487828168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
