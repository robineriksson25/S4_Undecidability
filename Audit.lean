import S4Undecidability
import Algebraic

/-! Print the transitive axioms of the main results. Run with `lake env lean Audit.lean`. -/

open S4Undecidability

#print axioms Summand.circleProduct
#print axioms Surgery.Filling.differences_generate
#print axioms Surgery.Filling.image_generated
#print axioms Graph.System.separate
#print axioms Graph.System.collapse
#print axioms S4Undecidability.Path.lemma_5_2
#print axioms Support.pair_mem
#print axioms Support.no_overlap
#print axioms Support.lift_and_clear
#print axioms Slices.exists_doubling
#print axioms Slices.reflection
#print axioms Slices.unit_of_ne_residue
#print axioms Slices.translation
#print axioms Slices.cancel_five
#print axioms Intersection.relabel_trans
#print axioms Intersection.substitution_injective
#print axioms Intersection.comparison_eq_one_iff
#print axioms Lift.filling
#print axioms Lift.Lifts.infinite_order
#print axioms Lift.Lifts.vertex
#print axioms Fresh.fresh_eq_one_iff
#print axioms Placement.ofCard
#print axioms Code.encode_injective
#print axioms Code.decode_apply
#print axioms Affine.cross
#print axioms Factors.project_surjective
#print axioms Factors.agree
#print axioms Orbit.membership
#print axioms Three.R_mem_commutator
#print axioms Three.U_mem_commutator
#print axioms Model.relator
#print axioms Reduction.faithful
#print axioms Reduction.exact_intersection
#print axioms Reduction.U_correct
#print axioms Reduction.path_cases
#print axioms Reduction.reduce_to_three
#print axioms Reduction.reduce_to_path
#print axioms Reduction.path_unsolvable
#print axioms Reduction.small_presentation
#print axioms PathSystem.Realizes.valid
#print axioms Six.fromPath
#print axioms Six.collapse
#print axioms Presentation.rels_finite
#print axioms Presentation.computable_family
#print axioms Characters.ψ_ratio
#print axioms Characters.χ_lab
#print axioms Attach.attach
#print axioms Last.independent
#print axioms Last.attach
#print axioms SixModel.fromPath_injective
#print axioms Tower.insert_vertex
#print axioms Tower.embedding
#print axioms Family.orders_of_lifts
#print axioms Family.embeds
#print axioms Family.trivial_iff
#print axioms Family.algorithm
#print axioms Family.reduction
#print axioms Family.undecidable
#print axioms Six.perfect
#print axioms RecognizableOn.pullback
#print axioms Family.transfer
#print axioms Family.perfect_promise
#print axioms Source.bound
#print axioms Source.path_finite
#print axioms Source.algebraic_alternative
#print axioms Source.no_recognizer
#print axioms Triangle.matrices
#print axioms Projective.act_mul
#print axioms Cyclic.good
#print axioms Unwrap.lift_exists
#print axioms Unwrap.eq_deck_zpow
#print axioms Action.lifts
#print axioms Action.vertex
#print axioms Action.orders
#print axioms Action.no_recognizer

#print axioms Undecidability.Host.exists_threeNineHost
#print axioms Algebraic.source
#print axioms Algebraic.alternative
#print axioms Algebraic.no_recognizer

#print axioms Certificate.Search.run
#print axioms Certificate.simply_connected
#print axioms Recognition.alternative
#print axioms Recognition.no_recognizer
#print axioms IsoCert.sound
#print axioms IsoCert.complete
#print axioms IsoCert.certificate_iff

#print axioms OAI.AlgebraicTopology.VanKampen.StarCover.mapping
#print axioms Eliminate.equivalence
#print axioms KillLoop.pushoutCyclicEquiv
#print axioms Gluing.exterior_bijective
#print axioms Gluing.filled
#print axioms Gluing.six
#print axioms Pieces.free_product
#print axioms Pieces.surgery
#print axioms Homology.abelianization_trivial
#print axioms Homology.second_vanishes
#print axioms Homology.middle_vanishes

#print axioms Spheres.two_open_sets
#print axioms Spheres.simply_connected
#print axioms Spheres.two
#print axioms Spheres.three
#print axioms Spheres.four
#print axioms Tube.based_bijective
#print axioms Tube.old_tube
#print axioms Tube.new_tube
#print axioms Tube.generator

#print axioms Collar.chart_bijective
#print axioms Collar.before_map
#print axioms Collar.generates
#print axioms Collar.surgery
#print axioms Puncture.neck_sc
#print axioms Puncture.capEquiv
#print axioms Puncture.SumCharts.center_trivial
#print axioms Puncture.SumCharts.side
#print axioms Puncture.SumCharts.start
#print axioms Puncture.SumCharts.surgery

#print axioms Dehn.presentation
#print axioms Pants.surjective
#print axioms Pants.kernel
#print axioms Pants.rels
#print axioms Pants.filling_group
#print axioms Solid.commutes
#print axioms Solid.boundary
#print axioms Solid.group_of_charts

#print axioms Attaching.glue
#print axioms Attaching.filling
#print axioms Attaching.primitive
#print axioms Attaching.windings
#print axioms Attaching.reads_slope
#print axioms Attaching.inCollar_meridian
#print axioms Attaching.group_of_gluing

#print axioms Seams.cuff_path
#print axioms Seams.boundary_relation
#print axioms Seams.free_basis
#print axioms Seams.filled

#print axioms Solid.center_coordinates
#print axioms Plane.domain_eq
#print axioms Plane.open_domain
#print axioms Plane.contract_patch
#print axioms Plane.contract_strip
#print axioms Plane.cover
#print axioms Plane.marked
#print axioms Plane.filled

#print axioms Cuffs.change_crossing
#print axioms Cuffs.read_arcs
#print axioms Cuffs.arc_circle
#print axioms Cuffs.annuli_disjoint
#print axioms Cuffs.marked_circles
#print axioms Polar.chart
#print axioms Oriented.traverse
#print axioms Oriented.once_eq
#print axioms Oriented.peripheral
#print axioms Oriented.marked_windings

#print axioms Solid.coordinates_slice
#print axioms EndChart.attach
#print axioms EndChart.height_eq
#print axioms EndChart.attach_slice
#print axioms Peripheral.split_boundary
#print axioms Peripheral.read_boundary
#print axioms Transport.compare
#print axioms Filling.matches_of_transition
#print axioms Filling.group_of_transition

#print axioms OpenStar.Data.mid_open
#print axioms OpenStar.Data.side_open
#print axioms OpenStar.Data.cover
#print axioms FilledSpace.diskPolar
#print axioms FilledSpace.open_right
#print axioms FilledSpace.data
#print axioms FilledSpace.charts
#print axioms FilledSpace.center_transition
#print axioms FilledSpace.connected
#print axioms FilledSpace.fundamentalGroup
