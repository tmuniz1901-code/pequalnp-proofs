import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_688 :
  ∀ (N : ℕ) (drop : ℕ → Bool) (F : PEqualNP.SyntacticFold.Folded)
      (x : Fin N → Bool) (j : ℕ),
    let zeroed := List.ofFn (fun k : Fin N => if drop k.val then false else x k)
    let free := ((List.finRange N).filter fun k => !(drop k.val)).map x
    (PEqualNP.SyntacticFold.dropInputs N drop F).eval free j = F.eval zeroed j := by
  decide +kernel
