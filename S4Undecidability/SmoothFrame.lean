module

public import S4Undecidability.SurgeryTransition
public import S4Undecidability.ShrinkFrames

/-! # Smooth product frames for surgery along circles -/

@[expose] public section
noncomputable section

namespace S4Undecidability.SmoothSurgery

open SmoothAtlas Collar Framed Set Topology
open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]

/-- A tube chart detects smoothness in the angular and disk coordinates,
in both directions. The angular coordinate is read as a unit complex number. -/
def Compatible (f : Old → Y) : Prop :=
  ∀ (u : E → Old) (x : E), ContinuousAt u x → (oldPlot u x ↔ plot (f ∘ u) x)

def HasSmoothFrame (c : C(Solid.T,Y)) : Prop :=
  ∃ f : Old → Y, IsOpenEmbedding f ∧ Compatible f ∧ ∀ t, f (Tubes.axis t) = c t

end S4Undecidability.SmoothSurgery

end
