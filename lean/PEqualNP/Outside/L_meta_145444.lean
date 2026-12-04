import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145444_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_145444_aux

open PEqualNP.Outside.L_meta_145444_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862189244076624093 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
