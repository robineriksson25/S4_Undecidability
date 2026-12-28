module

public import S4Undecidability.Exterior
public import S4Undecidability.SurgeryPolar

/-!
# Simultaneous replacement of framed circle tubes

Keep the complement of the old cores and glue in one open D² × S²
per tube along the punctured disk. The common radius is unchanged.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed.Tubes

open Collar Set Topology OAI.AlgebraicTopology.VanKampen

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (d : Tubes Y)

def data : OpenStar.Data Six.Idx d.outside New Overlap where
  left i z := ⟨d.tube i (old z), (d.tube_mem i _).mpr
    ((range_old _).mp (mem_range_self z))⟩
  right := fresh
  open_left i := (d.open_outside.isOpenEmbedding_subtypeVal.of_comp_iff _).mp
    ((d.embedding i).comp open_old)
  open_right := open_fresh
  apart := by
    intro i j ne
    apply disjoint_left.mpr
    rintro x ⟨z,rfl⟩ ⟨w,h⟩
    exact disjoint_left.mp (d.apart ne) (mem_range_self (old z)) ⟨old w,congrArg Subtype.val h⟩

abbrev Space := d.data.Space

theorem left_val (i : Six.Idx) (z : Overlap) :
    (d.data.left i z).val = d.tube i (old z) := rfl

end S4Undecidability.Framed.Tubes

end
