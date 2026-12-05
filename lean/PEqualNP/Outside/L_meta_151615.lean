import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151615_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_151615_aux

open PEqualNP.Outside.L_meta_151615_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399988123659091775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
