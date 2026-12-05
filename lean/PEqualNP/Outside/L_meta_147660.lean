import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147660_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147660_aux

open PEqualNP.Outside.L_meta_147660_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147660 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670214557695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
