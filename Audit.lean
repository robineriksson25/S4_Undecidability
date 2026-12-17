import S4Undecidability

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
