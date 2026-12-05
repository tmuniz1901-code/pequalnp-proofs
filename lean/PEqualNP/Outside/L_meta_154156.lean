import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154156_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154156_aux

open PEqualNP.Outside.L_meta_154156_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403510726640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
