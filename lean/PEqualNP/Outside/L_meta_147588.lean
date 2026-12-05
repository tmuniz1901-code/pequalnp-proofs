import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147588_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_147588_aux

open PEqualNP.Outside.L_meta_147588_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919127337762832448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
