import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68488

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [6, 16]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 18]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [11, 17]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 25]⟩,
    ⟨.or, [22, 26]⟩,
    ⟨.or, [23, 27]⟩,
    ⟨.or, [24, 28]⟩], 29⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_68488

theorem PEqualNP.Outside.L_meta_68488 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45679085401 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68488.witness, PEqualNP.Outside.L_meta_68488.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
