import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071932 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩,
       ⟨.or, [1, 5]⟩,
       ⟨.and, [0, 7]⟩,
       ⟨.or, [2, 6]⟩,
       ⟨.or, [8, 9]⟩,
       ⟨.or, [1, 6]⟩,
       ⟨.or, [4, 11]⟩,
       ⟨.and, [10, 12]⟩,
       ⟨.or, [2, 12]⟩,
       ⟨.or, [3, 13]⟩,
       ⟨.or, [10, 12]⟩,
       ⟨.and, [14, 15]⟩,
       ⟨.or, [15, 16]⟩,
       ⟨.not, [17]⟩,
       ⟨.and, [18, 19]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
