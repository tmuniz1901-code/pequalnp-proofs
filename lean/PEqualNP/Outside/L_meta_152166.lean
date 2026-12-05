import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152166_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_152166_aux

open PEqualNP.Outside.L_meta_152166_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924972227347406080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
