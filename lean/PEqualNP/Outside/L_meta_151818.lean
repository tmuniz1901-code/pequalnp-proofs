import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151818_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_151818_aux

open PEqualNP.Outside.L_meta_151818_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151818 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481133158640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
