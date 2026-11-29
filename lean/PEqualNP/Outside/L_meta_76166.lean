import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76166

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [7, 9]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.or, [11, 13]⟩,
     ⟨.or, [12, 13]⟩,
     ⟨.or, [6, 15]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.or, [12, 17]⟩,
     ⟨.or, [7, 14]⟩,
     ⟨.or, [6, 19]⟩,
     ⟨.and, [0, 20]⟩,
     ⟨.and, [1, 12]⟩,
     ⟨.and, [2, 18]⟩,
     ⟨.and, [3, 15]⟩,
     ⟨.and, [4, 16]⟩,
     ⟨.and, [5, 14]⟩,
     ⟨.or, [21, 22]⟩,
     ⟨.or, [23, 27]⟩,
     ⟨.or, [24, 28]⟩,
     ⟨.or, [25, 29]⟩,
     ⟨.or, [26, 30]⟩], 31⟩

lemma witnessLegal : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  intro i hi w hw
  have bound : i < 20 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 56362771127 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76166

theorem PEqualNP.Outside.L_meta_76166 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56362771127 (6 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_76166 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
