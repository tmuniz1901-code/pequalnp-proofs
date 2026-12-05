import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148853_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 7]⟩], 13⟩

end PEqualNP.Outside.L_meta_148853_aux

open PEqualNP.Outside.L_meta_148853_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899634462687232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
