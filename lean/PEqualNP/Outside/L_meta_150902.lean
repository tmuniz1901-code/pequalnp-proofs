import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150902_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_150902_aux

open PEqualNP.Outside.L_meta_150902_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859431345920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
