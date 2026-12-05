import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155338_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155338_aux

open PEqualNP.Outside.L_meta_155338_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215720670378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
