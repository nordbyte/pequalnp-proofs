import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59271 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375600 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩,
       ⟨.or, [1, 0]⟩,
       ⟨.or, [5, 1]⟩,
       ⟨.or, [5, 4]⟩,
       ⟨.or, [4, 6]⟩,
       ⟨.or, [6, 7]⟩,
       ⟨.not, [11]⟩,
       ⟨.not, [9]⟩,
       ⟨.and, [0, 13]⟩,
       ⟨.and, [10, 8]⟩,
       ⟨.and, [2, 3]⟩,
       ⟨.or, [12, 14]⟩,
       ⟨.or, [17, 15]⟩,
       ⟨.or, [18, 16]⟩,
       ⟨.not, [19]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
