import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68058

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.and, [9, 19]⟩,
    ⟨.and, [10, 17]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 26]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [25, 28]⟩], 29⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_68058

theorem PEqualNP.Outside.L_meta_68058 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12216397614 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68058.witness, PEqualNP.Outside.L_meta_68058.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
