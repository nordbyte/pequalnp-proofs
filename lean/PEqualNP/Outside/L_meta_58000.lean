import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182458 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩,
       ⟨.or, [4, 5]⟩,
       ⟨.or, [0, 1]⟩,
       ⟨.or, [0, 2]⟩,
       ⟨.and, [3, 9]⟩,
       ⟨.or, [6, 8]⟩,
       ⟨.or, [7, 10]⟩,
       ⟨.or, [11, 12]⟩,
       ⟨.not, [13]⟩,
       ⟨.and, [1, 9]⟩,
       ⟨.and, [11, 12]⟩,
       ⟨.or, [14, 16]⟩,
       ⟨.or, [15, 17]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
