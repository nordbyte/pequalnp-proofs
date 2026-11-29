import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81084

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [10, 11]⟩,
     ⟨.or, [6, 8]⟩,
     ⟨.or, [12, 13]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.or, [7, 12]⟩,
     ⟨.or, [7, 13]⟩,
     ⟨.and, [0, 11]⟩,
     ⟨.and, [1, 15]⟩,
     ⟨.and, [2, 16]⟩,
     ⟨.and, [3, 17]⟩,
     ⟨.and, [4, 12]⟩,
     ⟨.and, [5, 14]⟩,
     ⟨.or, [18, 19]⟩,
     ⟨.or, [20, 24]⟩,
     ⟨.or, [21, 25]⟩,
     ⟨.or, [22, 26]⟩,
     ⟨.or, [23, 27]⟩], 28⟩

lemma witnessLegal : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  have finite : ∀ i : Fin witness.gates.length, ∀ w ∈ (NestedCover.gateAt witness i.val).inputs,
      w < 12 + i.val := by decide +kernel
  intro i hi w hw
  exact finite ⟨i, hi⟩ w hw

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 57715664160 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_81084

theorem PEqualNP.Outside.L_meta_81084 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57715664160 (6 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_81084 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
