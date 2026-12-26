module

public import S4Undecidability.FourHomology
public import S4Undecidability.SurgeryEuler
public import S4Undecidability.Lemma31

/-!
# Proposition 2.1: from geometric charts to the integral homology promise

The six summands are the actual manifolds of Lemma 3.1. Only geometric
cover data, the attaching classes, compactness and separation remain
inputs. In particular no Betti numbers or Euler characteristics are assumed.
-/

@[expose] public section
noncomputable section

namespace S4Undecidability.Construction

open OAI.AlgebraicTopology AugmentedSingular AugmentedSingular.LocalHomology VanKampen
open FilledSpace Puncture SurgeryEuler
open scoped Manifold

def matrices (i : Six.Idx) := Attaching.filling (Six.primes i).1 (Six.primes i).2
abbrev Summand₃ (i : Six.Idx) := Space (matrices i)

theorem summand_euler (i : Six.Idx) : HasEulerCharacteristic ℚ (Summand₃ i) 0 := by
  let := compact (matrices i)
  let := hausdorff (matrices i)
  let := connected (matrices i)
  let := manifoldCharts (matrices i)
  let P := euclideanAtlas₃ (Summand₃ i)
  have hp : Monodromy.Perfect (PathDescent.LoopGroup (Summand₃ i)
      (FilledSpace.cover (matrices i)).basepoint) := perfect (Six.primes i).1 (Six.primes i).2
  have h : (chain ℚ (Summand₃ i)).RankOneAt (3+1) := by
    refine ⟨fun n hn => ?_, Monodromy.topRank P _ hp (by decide)⟩
    match n with
    | 0 => exact Suspension.vanishes_augmentation_of_nonempty
    | 1 => exact Paths.vanishes_reduced_zero
    | 2 => exact Monodromy.first _ hp
    | 3 => exact Monodromy.belowTop P _ hp (by decide)
    | 4 => contradiction
    | j+5 => exact vanishes_above_dimension P (by omega)
  simpa using SphereEuler.rank_one (n := 3) h

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem uncap {I : Type} [Finite I] {P : StarCover I Unit X} (c : Caps P) {e : ℤ}
    (h : HasEulerCharacteristic ℚ X e) : HasEulerCharacteristic ℚ P.U (e - Nat.card I) := by
  let := Collar.ball_contractible 4
  have b : HasEulerCharacteristic ℚ (Collar.Ball 4) 1 := HasEulerCharacteristic.contractible
  simpa using exterior P (fun i => b.homeomorph (c.cap i).symm)
    (fun i => SphereEuler.neck.homeomorph (c.neck i).symm) h

/-- A punctured S⁴ with the six punctured S¹ × Y(qᵢ) as arms. -/
structure Sum (C : StarCover Six.Idx Unit Y) where
  central : StarCover Six.Idx Unit Certificate.Sphere4
  centralCaps : Caps central
  centralChart : C.U ≃ₜ central.U
  neck : ∀ i, C.E i C.preferred ≃ₜ Neck
  product : ∀ i, StarCover Unit Unit (Solid.T × Summand₃ i)
  caps : ∀ i, Caps (product i)
  piece : ∀ i, C.V i ≃ₜ (product i).U

variable {C : StarCover Six.Idx Unit Y} (d : Sum C)

/-- Supply the group isomorphisms in the connected-sum calculation from
the fillings themselves, for q = 7, 11, 13, 17, 19, 23. -/
def Sum.charts : SumCharts C where
  centerCover := d.central
  centerCaps := d.centralCaps
  centerChart := d.centralChart
  neck := d.neck
  M := Summand₃
  top _ := inferInstance
  point i := (FilledSpace.cover (matrices i)).basepoint
  identify i := (FilledSpace.fundamentalGroup (Six.primes i).1 (Six.primes i).2).some
  capped := d.product
  caps := d.caps
  piece := d.piece

include d in
theorem Sum.euler : HasEulerCharacteristic ℚ Y (-10) := by
  let _ : Fintype PathSystem.Vertex := Fintype.ofEquiv _ Reduction.vertexEquiv
  have hc := uncap d.centralCaps SphereEuler.four
  rw [six_indices] at hc
  have side (i : Six.Idx) : HasEulerCharacteristic ℚ (C.V i) (-1) := by
    have h := uncap (d.caps i) (CircleEuler.product (summand_euler i))
    simpa using h.homeomorph (d.piece i).symm
  have h := filled C side (fun i => SphereEuler.neck.homeomorph (d.neck i).symm)
    (hc.homeomorph d.centralChart.symm)
  rw [six_indices] at h
  norm_num at h
  exact h

variable (before : StarCover Six.Idx Unit Y) (after : StarCover Six.Idx Unit X)

/-- The geometry needed to transfer the computation across the surgery. -/
structure Replacement where
  old : Collar.Tubes before
  new : ∀ i, after.V i ≃ₜ Collar.New
  overlap : ∀ i, after.E i after.preferred ≃ₜ Collar.Overlap
  outside : after.U ≃ₜ before.U

variable (r : Replacement before after) (R : FreeGroup Bool) (V : FreeGroup PathSystem.Vertex)

/-- The word read in the initial connected sum. Neither the access path
nor a choice of orientation on the surgery circle is canonical. -/
def boundaryWord (i : Six.Idx) : Eliminate.Start :=
  d.charts.start before.basepoint (before.fromU
    (transport r.outside after.center before.center (after.left i after.preferred
      (Collar.generator (r.overlap i) (after.overlapBasepoint i after.preferred)))))

def Attaches : Prop :=
  ∀ i, IsConj (Eliminate.surgeryWord R V i) (boundaryWord d before after r i) ∨
    IsConj (Eliminate.surgeryWord R V i) (boundaryWord d before after r i)⁻¹

include d r in
theorem euler : HasEulerCharacteristic ℚ X 2 :=
  six before after r.old r.new r.overlap r.outside.symm d.euler

theorem group (words : Attaches d before after r R V) :
    Nonempty (FundamentalGroup X after.basepoint ≃* Six.G R V) :=
  by
    let E := transport r.outside after.center before.center
    let S := d.charts.start before.basepoint
    apply Gluing.six before after r.old.bijective _ E S R V
    · intro i
      let z := Collar.generator (r.overlap i) (after.overlapBasepoint i after.preferred)
      have hz : Subgroup.zpowers z = ⊤ := Collar.generates _ _
      rcases words i with h | h
      · exact ⟨z,hz,h⟩
      · refine ⟨z⁻¹,by rw [Subgroup.zpowers_inv,hz],?_⟩
        rw [map_inv, map_inv]
        exact h
    · intro i
      have := Collar.new_sc
      have := (r.new i).toHomotopyEquiv.simplyConnectedSpace
      exact inferInstanceAs (Subsingleton (Loops (after.V i) (after.sideBasepoint i)))

section Local

open Topology Set OpenPartialHomeomorph

private theorem atlas_open (P : EuclideanAtlas X 4) {U : Set X} (ho : IsOpen U) :
    EuclideanAtlas U 4 := by
  intro x
  obtain ⟨f,hf,y,hy⟩ := P x
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((ho.preimage f.continuous).mem_nhds (show y ∈ f ⁻¹' U from (show f y ∈ U by rw [hy]; exact x.property)))
  let g := univBall y r
  have he : IsOpenEmbedding g := g.isOpenEmbedding (by simp [g])
  have mem (z) : f (g z) ∈ U := hs (by
    have h : g z ∈ g.target := g.map_source (by simp [g])
    rwa [show g.target = Metric.ball y r from univBall_target y hr] at h)
  let h := fun z => (⟨f (g z), mem z⟩ : U)
  have hh : IsOpenEmbedding h := (ho.isOpenEmbedding_subtypeVal.of_comp_iff h).mp (hf.comp he)
  refine ⟨⟨h, hh.continuous⟩,hh,0,Subtype.ext ?_⟩
  change f (univBall y r 0) = x.val
  rw [univBall_apply_zero, hy]

private theorem atlas_equiv (P : EuclideanAtlas X 4) (e : X ≃ₜ Y) :
    EuclideanAtlas Y 4 := by
  intro y
  obtain ⟨f,hf,x,hx⟩ := P (e.symm y)
  exact ⟨e.toContinuousMap.comp f,e.isOpenEmbedding.comp hf,x,
    (congrArg e hx).trans (e.apply_symm_apply y)⟩

private theorem atlas_cover {I : Type} (P : StarCover I Unit X)
    (a : EuclideanAtlas P.U 4) (b : ∀ i, EuclideanAtlas (P.V i) 4) :
    EuclideanAtlas X 4 := by
  intro x
  suffices ∀ U : Set X, IsOpen U → x ∈ U → EuclideanAtlas U 4 →
      ∃ f : C(Suspension.EuclideanSpaceModel 4,X), IsOpenEmbedding f ∧ x ∈ range f by
    rcases P.cover x with h | ⟨i,h⟩
    · exact this _ P.openU h a
    · exact this _ (P.openV i) h (b i)
  intro U ho hx ha
  obtain ⟨f,hf,y,hy⟩ := ha ⟨x,hx⟩
  exact ⟨(into U).comp f,ho.isOpenEmbedding_subtypeVal.comp hf,y,congrArg Subtype.val hy⟩

theorem product_atlas (i : Six.Idx) : EuclideanAtlas (Solid.T × Summand₃ i) 4 := by
  let _ := timeCharts
  let _ := manifoldCharts (matrices i)
  let _ : ChartedSpace (ℝ × Model₃) (Solid.T × Summand₃ i) :=
    prodChartedSpace ℝ Solid.T Model₃ (Summand₃ i)
  exact atlas_of_chartedSpace 𝓘(ℝ, ℝ × Model₃) (by rw [Module.finrank_prod, dimension]; simp)

theorem replacement_atlas : EuclideanAtlas Collar.New 4 := by
  let _ : ChartedSpace (Spheres.E 2) (Collar.Ball 2) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let _ : ChartedSpace (Spheres.E 2 × Spheres.E 2) Collar.New :=
    prodChartedSpace (Spheres.E 2) (Collar.Ball 2) (Spheres.E 2) (Spheres.Sphere 2)
  exact atlas_of_chartedSpace 𝓘(ℝ, Spheres.E 2 × Spheres.E 2)
    (by simp [Module.finrank_prod,Spheres.E])

include d in
theorem Sum.atlas : EuclideanAtlas Y 4 := by
  have sph : EuclideanAtlas Certificate.Sphere4 4 :=
    atlas_of_chartedSpace 𝓘(ℝ, Spheres.E 4) (by simp [Spheres.E])
  exact atlas_cover C (atlas_equiv (atlas_open sph d.central.openU) d.centralChart.symm)
    (fun i => atlas_equiv (atlas_open (product_atlas i) (d.product i).openU) (d.piece i).symm)

include d r in
theorem atlas : EuclideanAtlas X 4 :=
  atlas_cover after (atlas_equiv (atlas_open d.atlas before.openU) r.outside.symm)
    (fun i => atlas_equiv replacement_atlas (r.new i).symm)

end Local

/-- Both conclusions hold on the same space, even for nontrivial π₁. -/
theorem realization [T2Space X] [CompactSpace X]
    (words : Attaches d before after r R V) :
    Nonempty (FundamentalGroup X after.basepoint ≃* Six.G R V) ∧
      FourManifold.IntegralHomologySphere X := by
  let := after.connected
  have g := group d before after r R V words
  exact ⟨g, Monodromy.sixSphere (atlas d before after r) _ (euler d before after r) R V g⟩

end S4Undecidability.Construction

end
