import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158657_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_158657_aux

open PEqualNP.Outside.L_meta_158657_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835277960828995584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
