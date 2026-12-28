module

public import S4Undecidability.CutPaste

/-! # The pre- and post-surgery open covers with synchronized base paths -/

@[expose] public section
noncomputable section

namespace S4Undecidability.Framed.Tubes

open Collar Set Topology OAI.AlgebraicTopology.VanKampen

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (d : Tubes Y)

def start : Overlap := (0, ⟨EuclideanSpace.single 0 1, by simp⟩, ⟨1/2, by norm_num⟩)

def axis (x : Solid.T) : Old := (x, ⟨0,Metric.mem_ball_self (by norm_num)⟩)

def sectionMap (i : Six.Idx) : C(Solid.T,range (d.tube i)) :=
  ⟨fun x => ⟨_,mem_range_self (axis x)⟩,
    ((d.embedding i).continuous.comp (show Continuous axis by unfold axis; fun_prop)).subtype_mk _⟩

def oldChart (i : Six.Idx) := (d.embedding i).toIsEmbedding.toHomeomorph.symm
def bandChart (i : Six.Idx) := ((d.embedding i).comp open_old).toIsEmbedding.toHomeomorph.symm

variable [PathConnectedSpace Y]

def before : StarCover Six.Idx Unit Y := by
  let := d.connected_outside
  let := ball_contractible 3
  let := overlap_connected
  let side (i : Six.Idx) := (d.oldChart i).symm.pathConnectedSpace
  refine
    { U := d.outside
      V := fun i => range (d.tube i)
      E := fun i _ => range (d.tube i ∘ old)
      center := d.data.left none start
      sideBasepoint := fun i => d.sectionMap i 0
      overlapBasepoint := fun _ _ => ⟨_,mem_range_self start⟩
      overlap_subset_left := ?_
      overlap_subset_right := fun _ _ => range_comp_subset_range _ _
      common := ?_
      cover := d.cover
      disjoint_sides := d.apart
      disjoint_overlaps := fun _ _ _ h => (h (Subsingleton.elim _ _)).elim
      openU := d.open_outside
      openV := fun i => (d.embedding i).isOpen_range
      openE := fun i _ => ((d.embedding i).comp open_old).isOpen_range
      connU := d.connected_outside
      connV := side
      connE := fun i _ => (d.bandChart i).symm.pathConnectedSpace
      preferred := ()
      leftPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧
      rightPath := fun _ _ => ⟦PathConnectedSpace.somePath _ _⟧ }
  · rintro i _ _ ⟨z,rfl⟩
    exact (d.data.left i z).property
  · intro x i hx hy
    exact ⟨(),(d.overlap i) ▸ (show x ∈ d.outside ∩ range (d.tube i) from ⟨hx,hy⟩)⟩

def tubes : Collar.Tubes d.before where
  tube i := d.oldChart i
  overlap i := d.bandChart i
  angle i := by
    apply ContinuousMap.ext
    intro y
    obtain ⟨z,rfl⟩ := (d.bandChart i).symm.surjective y
    change (d.oldChart i ((d.oldChart i).symm (old z))).1 =
      (d.bandChart i ((d.bandChart i).symm z)).1
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, old_angle]

def inside : C(d.outside,range d.data.mid) :=
  ⟨fun x => ⟨_,mem_range_self x⟩,d.data.mid_open.continuous.subtype_mk _⟩

def after : StarCover Six.Idx Unit d.Space := by
  let := d.connected_outside
  let := overlap_connected
  let := new_sc
  let Q := d.data.cover d.before.center (fresh start) start
  exact { Q with leftPath := fun i _ => (d.before.leftPath i ()).map d.inside }

def replacement : Construction.Replacement d.before d.after where
  old := d.tubes
  new i := d.data.sideChart i
  overlap i := d.data.edgeChart i
  outside := d.data.centerChart

end S4Undecidability.Framed.Tubes

end
