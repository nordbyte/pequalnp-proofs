import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59329 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551086 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩,
       ⟨.or, [2, 6]⟩,
       ⟨.or, [4, 5]⟩,
       ⟨.and, [2, 3]⟩,
       ⟨.not, [1]⟩,
       ⟨.or, [0, 10]⟩,
       ⟨.or, [0, 9]⟩,
       ⟨.and, [7, 8]⟩,
       ⟨.or, [11, 13]⟩,
       ⟨.not, [12]⟩,
       ⟨.not, [13]⟩,
       ⟨.and, [15, 16]⟩,
       ⟨.or, [1, 17]⟩,
       ⟨.and, [14, 18]⟩,
       ⟨.and, [0, 7]⟩,
       ⟨.or, [19, 20]⟩], 21⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
