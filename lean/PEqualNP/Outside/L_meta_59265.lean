import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59265 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182328 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩,
       ⟨.or, [5, 6]⟩,
       ⟨.or, [1, 4]⟩,
       ⟨.or, [4, 7]⟩,
       ⟨.or, [3, 9]⟩,
       ⟨.and, [1, 10]⟩,
       ⟨.and, [2, 8]⟩,
       ⟨.or, [11, 12]⟩,
       ⟨.or, [0, 9]⟩,
       ⟨.and, [13, 14]⟩,
       ⟨.or, [13, 14]⟩,
       ⟨.and, [0, 10]⟩,
       ⟨.not, [16]⟩,
       ⟨.or, [17, 18]⟩,
       ⟨.or, [15, 19]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
