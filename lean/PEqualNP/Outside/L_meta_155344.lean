import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155344_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_155344_aux

open PEqualNP.Outside.L_meta_155344_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871298873361694805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
