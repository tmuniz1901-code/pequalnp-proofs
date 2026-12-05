import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153438_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_153438_aux

open PEqualNP.Outside.L_meta_153438_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408406306558299136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
