module

public import S4Undecidability.FilledSpace

/-! # Local Euclidean structure and countability of the three fillings -/

@[expose] public section
noncomputable section

namespace S4Undecidability.FilledSpace

open Solid Pants Attaching Peripheral Plane Topology Set TopologicalSpace

abbrev Model₃ := ℝ × ℝ × ℝ

theorem dimension : Module.finrank ℝ Model₃ = 3 := by
  simp [Model₃, Module.finrank_prod]

/-- Use actual local inverses to the period-one quotient on the circle. -/
@[instance_reducible] def timeCharts : ChartedSpace ℝ T :=
  (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).chartedSpace QuotientAddGroup.mk_surjective

def planeCoordinates : OpenPartialHomeomorph Surface E :=
  letI : Nonempty Surface := ⟨Plane.cover.basepoint⟩
  Plane.open_domain.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _

def diskCoordinates : OpenPartialHomeomorph Disk E :=
  letI : Nonempty Disk := ⟨⟨0,Metric.mem_ball_self (by norm_num)⟩⟩
  (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Disk → Spheres.E 2)).transHomeomorph
      (iso.symm.toHomeomorph.trans Complex.equivRealProdCLM.toHomeomorph)

variable (m : Port → MatrixData)

/-- Product charts on the center, with fiber coordinate first. -/
def centralChart (x : T) : OpenPartialHomeomorph (Space m) Model₃ :=
  ((Homeomorph.prodComm Surface T).transOpenPartialHomeomorph
    ((timeCharts.chartAt x).prod planeCoordinates)).liftOpenEmbedding (data m).mid_open

/-- Product charts on each open solid torus, with longitude first. -/
def tubeChart (i : Port) (x : T) : OpenPartialHomeomorph (Space m) Model₃ :=
  ((timeCharts.chartAt x).prod diskCoordinates).liftOpenEmbedding ((data m).side_open i)

theorem central_mem (p : Base) : (data m).mid p ∈ (centralChart m p.2).source := by
  rw [centralChart, OpenPartialHomeomorph.liftOpenEmbedding_source]
  exact ⟨p, ⟨timeCharts.mem_chart_source p.2, mem_univ _⟩, rfl⟩

theorem tube_mem (i : Port) (p : Interior) : (data m).side i p ∈ (tubeChart m i p.1).source := by
  rw [tubeChart, OpenPartialHomeomorph.liftOpenEmbedding_source]
  exact ⟨p, ⟨timeCharts.mem_chart_source p.1, mem_univ _⟩, rfl⟩

/-- The atlas consists of precisely the central and side product charts. -/
@[instance_reducible] def manifoldCharts : ChartedSpace Model₃ (Space m) where
  atlas := range (centralChart m) ∪ ⋃ i, range (tubeChart m i)
  chartAt
    | .central p => centralChart m p.2
    | .extra i p _ => tubeChart m i p.1
  mem_chart_source p := by
    cases p with
    | central p => exact central_mem m p
    | extra i p h =>
      have hy := tube_mem m i p
      rw [OpenStar.Data.side, dite_eq_right h] at hy
      exact hy
  chart_mem_atlas p := by
    cases p with
    | central p => exact Or.inl ⟨_,rfl⟩
    | extra i p _ => exact Or.inr (mem_iUnion.mpr ⟨i,_,rfl⟩)

open scoped Manifold

theorem topologicalManifold :
    letI := manifoldCharts m
    IsManifold 𝓘(ℝ, Model₃) 0 (Space m) := by
  let _ := manifoldCharts m
  infer_instance

theorem secondCountable : SecondCountableTopology (Space m) := by
  let : Finite Port := Finite.of_surjective
    (fun n : Fin 3 => ![Port.first,Port.second,Port.third] n)
    (by rintro (_|_|_); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩)
  let U : Option Port → Set (Space m)
    | none => range (data m).mid
    | some i => range ((data m).side i)
  let sc : ∀ i, SecondCountableTopology (U i)
    | none => (data m).centerChart.secondCountableTopology
    | some i => ((data m).sideChart i).secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
  · rintro (_|i)
    · exact (data m).mid_open.isOpen_range
    · exact ((data m).side_open i).isOpen_range
  · apply eq_univ_of_forall
    intro p
    rcases (cover m).cover p with h | ⟨i,h⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    · exact mem_iUnion.mpr ⟨some i,h⟩

end S4Undecidability.FilledSpace

end
