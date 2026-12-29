import LonelyRunnerPQ

-- Axiom audit for EVERY main theorem in LonelyRunnerPQ.
-- Expected: zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`.

#print axioms LonelyRunnerPQ.q3_necessity
#print axioms LonelyRunnerPQ.q3_non_mult_three
#print axioms LonelyRunnerPQ.equilateral_arc_hit
#print axioms LonelyRunnerPQ.half_floor_ge_third
#print axioms LonelyRunnerPQ.equilateral_arc_hit_scaled
#print axioms LonelyRunnerPQ.q3_exact_sufficiency
#print axioms LonelyRunnerPQ.exists_mod_mul_eq
#print axioms LonelyRunnerPQ.q3_complete_iff
#print axioms LonelyRunnerPQ.universal_non_multiple_criterion
#print axioms LonelyRunnerPQ.universal_non_multiple_tuple
#print axioms LonelyRunnerPQ.endpoint_gap_lower_bound
#print axioms LonelyRunnerPQ.interval_contains_integer
#print axioms LonelyRunnerPQ.interval_contains_q_consecutive
#print axioms LonelyRunnerPQ.phi_ge_two_explicit
#print axioms LonelyRunnerPQ.reduced_pigeonhole_coprime
#print axioms LonelyRunnerPQ.consecutive_has_coprime_pq
#print axioms LonelyRunnerPQ.tight_reduced_obstruction
#print axioms LonelyRunnerPQ.tight_standard_denom_collapse
#print axioms LonelyRunnerPQ.tight_standard_obstruction_q_mult
#print axioms LonelyRunnerPQ.q3_unique_tight_pair
#print axioms LonelyRunnerPQ.mem_scaled_interval_iff
#print axioms LonelyRunnerPQ.interval_lattice_count_bound
#print axioms LonelyRunnerPQ.multi_interval_lattice_count_bound
#print axioms LonelyRunnerPQ.q3_tight_12_verified
#print axioms LonelyRunnerPQ.q4_tight_123_verified
#print axioms LonelyRunnerPQ.q5_tight_1347_verified
#print axioms LonelyRunnerPQ.q6_tight_13459_verified
#print axioms LonelyRunnerPQ.q4_134_fails_p5_verified
