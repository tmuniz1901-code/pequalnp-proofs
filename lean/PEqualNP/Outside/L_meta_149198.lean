import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149198_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_149198_aux

open PEqualNP.Outside.L_meta_149198_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292738789900288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
