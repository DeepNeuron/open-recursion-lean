import OpenRecursion

open OpenRecursion.P034.Discovery

-- These two worlds agree on the three adjacent comparisons.
def independent : World := ⟨0, 1, 2, 3⟩
def repeated : World := ⟨0, 1, 0, 1⟩

example : old independent = old repeated := by decide
example : qualifies independent ≠ qualifies repeated := by decide

-- One additional, adaptively selected bit suffices for every world in this model.
example (w : World) : decode (old w) (disclose (old w) (fresh w)) = qualifies w :=
  sufficient w

#check OpenRecursion.CIP001.admitted_checks
#print axioms OpenRecursion.P034.Discovery.sufficient
