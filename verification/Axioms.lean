module

import PierceResults

-- PierceResidues
#print axioms PierceResidues.split_gcd
#print axioms PierceResidues.den_pos
#print axioms PierceResidues.den_mul
#print axioms PierceResidues.period_mul
#print axioms PierceResidues.den_period
#print axioms PierceResidues.run_formula
#print axioms PierceResidues.run_admissible
#print axioms PierceResidues.phase_difference
#print axioms PierceResidues.periods_gcd
#print axioms PierceResidues.compatible_iff
#print axioms PierceResidues.common_ending
#print axioms PierceResidues.conductor_test

-- PierceGrid
#print axioms PierceResidues.Valid.prod_pos
#print axioms PierceResidues.affine_cons
#print axioms PierceResidues.affine_formula
#print axioms PierceResidues.Trace.value
#print axioms PierceResidues.inverse
#print axioms PierceResidues.scaled_formula
#print axioms PierceResidues.inverse_unique
#print axioms PierceResidues.grid_iff

-- PierceSampling
#print axioms PierceResidues.mem_sample
#print axioms PierceResidues.progression
#print axioms PierceResidues.crt_test
#print axioms PierceResidues.two_classes
#print axioms PierceResidues.overlap_discrepancy
#print axioms PierceResidues.sampling
#print axioms PierceResidues.common_ending_bilinear

-- PierceEnding
#print axioms PierceResidues.rms_mono
#print axioms PierceResidues.rms_mul
#print axioms PierceResidues.rms_add
#print axioms PierceResidues.rms_sum
#print axioms PierceResidues.Ending.push_pos
#print axioms PierceResidues.Ending.mass_pos
#print axioms PierceResidues.Ending.cap_pos
#print axioms PierceResidues.Ending.mass_le
#print axioms PierceResidues.Ending.push_weighted
#print axioms PierceResidues.Ending.mass_support
#print axioms PierceResidues.Ending.cap_support
#print axioms PierceResidues.Ending.push_total
#print axioms PierceResidues.Ending.mass_total
#print axioms PierceResidues.Ending.cap_total
#print axioms PierceResidues.Ending.radius_zero
#print axioms PierceResidues.Ending.radius_succ
#print axioms PierceResidues.Ending.iteration
#print axioms PierceResidues.Ending.radius_atom
#print axioms PierceResidues.Ending.cap_bound
#print axioms PierceResidues.Ending.sum_ending

-- PierceDigits
#print axioms PierceResidues.divisible_sum
#print axioms PierceResidues.mult_sq
#print axioms PierceResidues.divisible_pair
#print axioms PierceResidues.equal_digit
#print axioms PierceResidues.Div.dvd
#print axioms PierceResidues.stepFactor_dvd
#print axioms PierceResidues.digitWeight_bounds
#print axioms PierceResidues.digitWeight_half
#print axioms PierceResidues.averageWeight_sum
#print axioms PierceResidues.average_test
#print axioms PierceResidues.digitEnding_cost
#print axioms PierceResidues.ordered_tail

-- PierceLow
#print axioms PierceResidues.local_apply
#print axioms PierceResidues.local_mult
#print axioms PierceResidues.local_sum_mul
#print axioms PierceResidues.local_sum_pp
#print axioms PierceResidues.weight_nonneg
#print axioms PierceResidues.local_sum_bound
#print axioms PierceResidues.lowStep_le
#print axioms PierceResidues.tau_ge_one
#print axioms PierceResidues.lowStep_first
#print axioms PierceResidues.lowStep_gain
#print axioms PierceResidues.lowStep_one
#print axioms PierceResidues.low_envelope
#print axioms PierceResidues.unit_expansion
#print axioms PierceResidues.sum_on_multiples
#print axioms PierceResidues.ramanujan
#print axioms PierceResidues.amplitude_phased
#print axioms PierceResidues.amplitude_first
#print axioms PierceResidues.ideal_contraction

-- PierceInitial
#print axioms PierceResidues.update_scaled
#print axioms PierceResidues.competitor
#print axioms PierceResidues.trace_back
#print axioms PierceResidues.initial_progression
#print axioms PierceResidues.same_progression
#print axioms PierceResidues.tail_divides
#print axioms PierceResidues.initial_divides

-- PierceTransfer
#print axioms PierceResidues.sample_card
#print axioms PierceResidues.sample_cauchy
#print axioms PierceResidues.sample_abs
#print axioms PierceResidues.sample_records
#print axioms PierceResidues.Transfer.gap_triangle
#print axioms PierceResidues.Transfer.contraction
#print axioms PierceResidues.Transfer.mixing
#print axioms PierceResidues.Transfer.accumulate
#print axioms PierceResidues.Transfer.gap_omissions
#print axioms PierceResidues.Transfer.restore

-- PierceLifts
#print axioms PierceResidues.Lifts.root_mod
#print axioms PierceResidues.Lifts.root_congr
#print axioms PierceResidues.Lifts.root_norm
#print axioms PierceResidues.Lifts.mul_star
#print axioms PierceResidues.Lifts.roots
#print axioms PierceResidues.Lifts.frame_sum
#print axioms PierceResidues.Lifts.frame
#print axioms PierceResidues.Lifts.fiber_sub
#print axioms PierceResidues.Lifts.fiber_test
#print axioms PierceResidues.Lifts.fiber_frame
#print axioms PierceResidues.Lifts.fiber_perm
#print axioms PierceResidues.Lifts.pack_left
#print axioms PierceResidues.Lifts.pack_right
#print axioms PierceResidues.Lifts.pack_bij
#print axioms PierceResidues.Lifts.pack_test
#print axioms PierceResidues.Lifts.fiber_product
#print axioms PierceResidues.Lifts.fiber_card_mul
#print axioms PierceResidues.Lifts.prime_fiber
#print axioms PierceResidues.Lifts.fiber_sum_mul
#print axioms PierceResidues.Lifts.fiber_bound
#print axioms PierceResidues.Lifts.phase_split
#print axioms PierceResidues.Lifts.fiber_card_perm
#print axioms PierceResidues.Lifts.factor_bound
#print axioms PierceResidues.Lifts.factor_one
#print axioms PierceResidues.Lifts.phase_pull
#print axioms PierceResidues.Lifts.digit_unique
#print axioms PierceResidues.Lifts.insert_projection

-- PierceFourier
#print axioms PierceResidues.Fourier.char_norm
#print axioms PierceResidues.Fourier.orth
#print axioms PierceResidues.Fourier.restricted_parseval
#print axioms PierceResidues.Fourier.project_formula
#print axioms PierceResidues.Fourier.project_inner
#print axioms PierceResidues.Fourier.project_energy
#print axioms PierceResidues.Fourier.frame
#print axioms PierceResidues.Fourier.one_omitted
#print axioms PierceResidues.Fourier.full_frame
#print axioms PierceResidues.Fourier.gauss_bound
#print axioms PierceResidues.Fourier.mean_le
#print axioms PierceResidues.Fourier.factor_mean
#print axioms PierceResidues.Fourier.killed_le
#print axioms PierceResidues.Fourier.pull
#print axioms PierceResidues.Fourier.count_energy
#print axioms PierceResidues.Fourier.mult_energy
#print axioms PierceResidues.Fourier.paired
#print axioms PierceResidues.Fourier.fiber_control
#print axioms PierceResidues.Fourier.phase_average
#print axioms PierceResidues.Fourier.phase_injective
#print axioms PierceResidues.Fourier.local_change
#print axioms PierceResidues.Fourier.distinct_change
#print axioms PierceResidues.Fourier.character_orth
#print axioms PierceResidues.Fourier.product_pairs
#print axioms PierceResidues.Fourier.pairs_bound
#print axioms PierceResidues.Fourier.product_multiplicity
#print axioms PierceResidues.Fourier.moment
#print axioms PierceResidues.Fourier.uniform_units
#print axioms PierceResidues.Fourier.kernel_vanish
#print axioms PierceResidues.Fourier.kernel_bound
#print axioms PierceResidues.Fourier.shift_identity
#print axioms PierceResidues.Fourier.single_entry
#print axioms PierceResidues.Fourier.sum_entries
#print axioms PierceResidues.Fourier.kernel_size
#print axioms PierceResidues.Fourier.kernel_param
#print axioms PierceResidues.Fourier.kernel_injection
#print axioms PierceResidues.Fourier.kernel_average
#print axioms PierceResidues.Fourier.matrixEntry_eq
#print axioms PierceResidues.Fourier.matrix_bound
#print axioms PierceResidues.Fourier.matrix_vanish
#print axioms PierceResidues.Fourier.schur
#print axioms PierceResidues.Fourier.translate
#print axioms PierceResidues.Fourier.exceptional
#print axioms PierceResidues.Fourier.encode_split
#print axioms PierceResidues.Fourier.multiplicity
#print axioms PierceResidues.Fourier.phase_reduce
#print axioms PierceResidues.Fourier.parseval_injection
#print axioms PierceResidues.Fourier.kernel_index_mod
#print axioms PierceResidues.Fourier.unit_frame

-- PierceProjection
#print axioms PierceResidues.Fourier.affine_vanish
#print axioms PierceResidues.Fourier.affine_last
#print axioms PierceResidues.Fourier.affine_bound
#print axioms PierceResidues.Fourier.index_eq
#print axioms PierceResidues.Fourier.index_unit
#print axioms PierceResidues.Fourier.index_sum
#print axioms PierceResidues.Fourier.amplitude_bound
#print axioms PierceResidues.Fourier.amplitude_one
#print axioms PierceResidues.Fourier.relative_phi
#print axioms PierceResidues.Fourier.ker_card
#print axioms PierceResidues.Fourier.relative_kernel
#print axioms PierceResidues.Fourier.reduce_twice
#print axioms PierceResidues.Fourier.forget
#print axioms PierceResidues.Fourier.two_reductions
#print axioms PierceResidues.Fourier.down_bijective
#print axioms PierceResidues.Fourier.join_bijective
#print axioms PierceResidues.Fourier.phase_scale
#print axioms PierceResidues.Fourier.disjoint_steps
#print axioms PierceResidues.Fourier.phase_transport
#print axioms PierceResidues.Fourier.remaining_eq
#print axioms PierceResidues.Fourier.split_eq
#print axioms PierceResidues.Fourier.split_dvd
#print axioms PierceResidues.Fourier.unit_pull
#print axioms PierceResidues.Fourier.lift_norm
#print axioms PierceResidues.Fourier.lift_bound
#print axioms PierceResidues.Fourier.unit_lift_bound
#print axioms PierceResidues.Fourier.digit_phase
#print axioms PierceResidues.Fourier.digit_projection
#print axioms PierceResidues.Fourier.average_range
#print axioms PierceResidues.Fourier.fiberProj_range
#print axioms PierceResidues.Fourier.mode_pair
#print axioms PierceResidues.Fourier.projection_pythagoras
#print axioms PierceResidues.Fourier.projection_contract
#print axioms PierceResidues.Fourier.unit_phase_average
#print axioms PierceResidues.Fourier.replace_input

-- PierceSpectrum
#print axioms PierceResidues.Fourier.energy_nonneg
#print axioms PierceResidues.Fourier.bracket_self
#print axioms PierceResidues.Fourier.bracket_symm
#print axioms PierceResidues.Fourier.bracket_cauchy
#print axioms PierceResidues.Fourier.synth_pair
#print axioms PierceResidues.Fourier.reconstruction
#print axioms PierceResidues.Fourier.parseval
#print axioms PierceResidues.Fourier.phasedLift_energy
#print axioms PierceResidues.Fourier.matrix_as_coeff
#print axioms PierceResidues.Fourier.matrix_action
#print axioms PierceResidues.Fourier.projection_energy
#print axioms PierceResidues.Fourier.synthesized_energy
#print axioms PierceResidues.Fourier.exceptional_lift
#print axioms PierceResidues.Fourier.projected_character
#print axioms PierceResidues.Fourier.matrix_sharp
#print axioms PierceResidues.Fourier.compressed
#print axioms PierceResidues.Fourier.spectral_bound
#print axioms PierceResidues.Fourier.eligible_spectrum
#print axioms PierceResidues.Fourier.eligible_lift
#print axioms PierceResidues.Fourier.character_lift
#print axioms PierceResidues.Fourier.lift_synth
#print axioms PierceResidues.Fourier.two_sets
#print axioms PierceResidues.Fourier.fourier_shift
#print axioms PierceResidues.Fourier.conv_coeff
#print axioms PierceResidues.Fourier.conv_norm
#print axioms PierceResidues.Fourier.conv_energy
#print axioms PierceResidues.Fourier.conv_split
#print axioms PierceResidues.Fourier.coeff_char
#print axioms PierceResidues.Fourier.coeff_synth
#print axioms PierceResidues.Fourier.energy_synth
#print axioms PierceResidues.Fourier.lift_split
#print axioms PierceResidues.Fourier.Alphabet.spectral_mass
#print axioms PierceResidues.Fourier.Alphabet.mass_bound
#print axioms PierceResidues.Fourier.Alphabet.last_step
#print axioms PierceResidues.Fourier.Alphabet.small_sum
#print axioms PierceResidues.Fourier.Alphabet.count
#print axioms PierceResidues.Fourier.large_gcd
#print axioms PierceResidues.Fourier.small_gcd
#print axioms PierceResidues.Fourier.unscale
#print axioms PierceResidues.Fourier.blocks_counting

-- PierceOrdered
#print axioms PierceResidues.Fourier.norm_sq_cross
#print axioms PierceResidues.Fourier.cross_blend
#print axioms PierceResidues.Fourier.ordered_plus
#print axioms PierceResidues.Fourier.ordered_recurrence
#print axioms PierceResidues.Fourier.shift_bound
#print axioms PierceResidues.Fourier.ordered_sum
#print axioms PierceResidues.Fourier.absorb
#print axioms PierceResidues.Fourier.weighted_tail
#print axioms PierceResidues.Fourier.ordered_decay
#print axioms PierceResidues.Fourier.equal_digit_complex
#print axioms PierceResidues.Fourier.diagonal_complex
#print axioms PierceResidues.Fourier.multiples_weight
#print axioms PierceResidues.Fourier.single_diagonal
#print axioms PierceResidues.Fourier.diagonal_error
#print axioms PierceResidues.Fourier.diag_change
#print axioms PierceResidues.Fourier.charge_total
#print axioms PierceResidues.Fourier.charge_dot
#print axioms PierceResidues.Fourier.single_step
#print axioms PierceResidues.Fourier.Bounds.nonnegative
#print axioms PierceResidues.Fourier.Bounds.total
#print axioms PierceResidues.Fourier.Bounds.step
#print axioms PierceResidues.Fourier.Bounds.decay

-- PierceRefined
#print axioms PierceResidues.Refined.half_apply
#print axioms PierceResidues.Refined.half_mult
#print axioms PierceResidues.Refined.half_sum_pp
#print axioms PierceResidues.Refined.B_nonneg
#print axioms PierceResidues.Refined.B_mul
#print axioms PierceResidues.Refined.majorants
#print axioms PierceResidues.Refined.coords_size
#print axioms PierceResidues.Refined.first_norm
#print axioms PierceResidues.Refined.refined_two
#print axioms PierceResidues.Refined.refined_later
#print axioms PierceResidues.Refined.refined_ideal

-- PierceWords
#print axioms PierceResidues.Paper.full_card
#print axioms PierceResidues.Paper.Q_eq
#print axioms PierceResidues.Paper.len_pos
#print axioms PierceResidues.Paper.valid_mem
#print axioms PierceResidues.Paper.valid_sorted
#print axioms PierceResidues.Paper.next_smaller
#print axioms PierceResidues.Paper.cut_spec
#print axioms PierceResidues.Paper.cut_grid
#print axioms PierceResidues.Paper.digits_subset
#print axioms PierceResidues.Paper.digits_card
#print axioms PierceResidues.Paper.digits_le_len
#print axioms PierceResidues.Paper.last_below
#print axioms PierceResidues.Paper.product_pos
#print axioms PierceResidues.Paper.product_le
#print axioms PierceResidues.Paper.product_digits
#print axioms PierceResidues.Paper.same_word
#print axioms PierceResidues.Paper.diameter
#print axioms PierceResidues.Paper.cylinder_bound

-- PierceIndependent
#print axioms PierceResidues.Paper.mem_words
#print axioms PierceResidues.Paper.words_sub
#print axioms PierceResidues.Paper.mass_nonneg
#print axioms PierceResidues.Paper.mass_pos
#print axioms PierceResidues.Paper.mass_mul
#print axioms PierceResidues.Paper.telescope
#print axioms PierceResidues.Paper.generating
#print axioms PierceResidues.Paper.mass_sum
#print axioms PierceResidues.Paper.moment
#print axioms PierceResidues.Paper.mu_bounds
#print axioms PierceResidues.Paper.count_lower_tail
#print axioms PierceResidues.Paper.small_count

-- PierceShort
#print axioms PierceResidues.Paper.short_cover
#print axioms PierceResidues.Paper.round_cut
#print axioms PierceResidues.Paper.short_log_choice
#print axioms PierceResidues.Paper.short_unrestricted
#print axioms PierceResidues.Paper.prod_le_card_mul_prod_sub
#print axioms PierceResidues.Paper.card_reduced_eq
#print axioms PierceResidues.Paper.le_totient_mul
#print axioms PierceResidues.Paper.card_primeFactors_le_logb
#print axioms PierceResidues.Paper.card_reduced_ge
#print axioms PierceResidues.Paper.Grid.sub
#print axioms PierceResidues.Paper.Grid.pos
#print axioms PierceResidues.Paper.Grid.ratio
#print axioms PierceResidues.Paper.short_ratio_bound
#print axioms PierceResidues.Paper.shortConstant_pos
#print axioms PierceResidues.Paper.short_tail

-- PierceStatements
#print axioms PierceResidues.Paper.hist_explicit
#print axioms PierceResidues.Paper.hist_total
#print axioms PierceResidues.Paper.distanceLE_iff
#print axioms PierceResidues.Paper.count_test

-- PierceMean
#print axioms PierceResidues.Paper.rate_pos
#print axioms PierceResidues.Paper.long_log_choice
#print axioms PierceResidues.Paper.rate_le
#print axioms PierceResidues.Paper.long_tail
#print axioms PierceResidues.Paper.all_tail
#print axioms PierceResidues.Paper.mean_lower
#print axioms PierceResidues.Paper.from_tail
#print axioms PierceResidues.Paper.logN_top
#print axioms PierceResidues.Paper.loglogN_top
#print axioms PierceResidues.Paper.eventually_range
#print axioms PierceResidues.Paper.eventually_small
#print axioms PierceResidues.Paper.main_of_comparison

-- PierceInterior
#print axioms PierceResidues.Paper.sorted_valid
#print axioms PierceResidues.Paper.listed_valid
#print axioms PierceResidues.Paper.listed_set
#print axioms PierceResidues.Paper.listed_product
#print axioms PierceResidues.Paper.cut_listed
#print axioms PierceResidues.Paper.cut_unique
#print axioms PierceResidues.Paper.endpoint_iff
#print axioms PierceResidues.Paper.mem_openStarts
#print axioms PierceResidues.Paper.openWord_count
#print axioms PierceResidues.Paper.openWord_discrepancy

-- PierceDirect
#print axioms PierceResidues.Paper.avg_const
#print axioms PierceResidues.Paper.avg_add
#print axioms PierceResidues.Paper.avg_neg
#print axioms PierceResidues.Paper.model_const
#print axioms PierceResidues.Paper.model_add
#print axioms PierceResidues.Paper.model_neg
#print axioms PierceResidues.Paper.avg_bound
#print axioms PierceResidues.Paper.model_bound
#print axioms PierceResidues.Paper.open_sum_le
#print axioms PierceResidues.Paper.open_lower
#print axioms PierceResidues.Paper.nonneg_test
#print axioms PierceResidues.Paper.retain_words
#print axioms PierceResidues.Paper.large_word_mass
#print axioms PierceResidues.Paper.word_log
#print axioms PierceResidues.Paper.direct_error
#print axioms PierceResidues.Paper.direct_size
#print axioms PierceResidues.Paper.direct
#print axioms PierceResidues.Paper.direct_words
#print axioms PierceResidues.Paper.direct_termination

-- PierceSubgrid
#print axioms PierceResidues.Paper.cut_scale
#print axioms PierceResidues.Paper.digits_scale
#print axioms PierceResidues.Paper.full_scale
#print axioms PierceResidues.Paper.avg_scale
#print axioms PierceResidues.Paper.coeff_recover
#print axioms PierceResidues.Paper.tau_nonneg
#print axioms PierceResidues.Paper.tau_one_le
#print axioms PierceResidues.Paper.tau_pos
#print axioms PierceResidues.Paper.coeff_bound
#print axioms PierceResidues.Paper.gcd_test
#print axioms PierceResidues.Paper.gcd_grid_sum
#print axioms PierceResidues.Paper.gcd_model_sum
#print axioms PierceResidues.Paper.distance_scaled
#print axioms PierceResidues.Paper.recordLawAt.trivial
#print axioms PierceResidues.Paper.joint_invert
#print axioms PierceResidues.Paper.joint_full
#print axioms PierceResidues.Paper.joint_reduced
#print axioms PierceResidues.Paper.reduced_termination
#print axioms PierceResidues.Paper.comparison_of_joint

-- PierceDivisors
#print axioms PierceResidues.Paper.tau_mono
#print axioms PierceResidues.Paper.tau_prime_pow
#print axioms PierceResidues.Paper.tau_submul
#print axioms PierceResidues.Paper.tau_log_sum
#print axioms PierceResidues.Paper.log_factor_sum
#print axioms PierceResidues.Paper.prime_exp_le
#print axioms PierceResidues.Paper.log_tau_bound
#print axioms PierceResidues.Paper.eventually_log_tau
#print axioms PierceResidues.Paper.harmonic_one_le
#print axioms PierceResidues.Paper.harmonic_mono
#print axioms PierceResidues.Paper.divisor_convolution
#print axioms PierceResidues.Paper.tau_square_three
#print axioms PierceResidues.Paper.divisor_average
#print axioms PierceResidues.Paper.tau_average
#print axioms PierceResidues.Paper.square_average
#print axioms PierceResidues.Paper.subgrid_cost
#print axioms PierceResidues.Paper.mangoldt_nonneg
#print axioms PierceResidues.Paper.mangoldt_sum
#print axioms PierceResidues.Paper.log_average

-- PierceHarmonic
#print axioms PierceResidues.Paper.harmonic_initial
#print axioms PierceResidues.Paper.divisor_sub_log
#print axioms PierceResidues.Paper.mangoldt_multiples
#print axioms PierceResidues.Paper.twice_floor
#print axioms PierceResidues.Paper.mangoldt_initial
#print axioms PierceResidues.Paper.mangoldt_initial_real
#print axioms PierceResidues.Paper.mangoldt_divisors
#print axioms PierceResidues.Paper.harmonic_bound_at
#print axioms PierceResidues.Paper.harmonic_bound
#print axioms PierceResidues.Paper.squarefree_harmonic
#print axioms PierceResidues.Paper.square_product
#print axioms PierceResidues.Paper.totient_ratio
#print axioms PierceResidues.Paper.totient_harmonic
#print axioms PierceResidues.Paper.reduced_cost

-- PierceInversion
#print axioms PierceResidues.Paper.lift_ge
#print axioms PierceResidues.Paper.lift_joint
#print axioms PierceResidues.Paper.subgrid_transfer
#print axioms PierceResidues.Paper.comparisonAt.mono
#print axioms PierceResidues.Paper.power_absorb
#print axioms PierceResidues.Paper.lift_decay
#print axioms PierceResidues.Paper.cutoff_log
#print axioms PierceResidues.Paper.uniform_lift
#print axioms PierceResidues.Paper.subgrid_direct
#print axioms PierceResidues.Paper.comparison_short

-- PierceWeights
#print axioms PierceResidues.Paper.discrepancy_congr
#print axioms PierceResidues.Paper.unweight
#print axioms PierceResidues.Paper.exponent_filter
#print axioms PierceResidues.Paper.weighted_exact
#print axioms PierceResidues.Paper.extra_prime
#print axioms PierceResidues.Paper.correction_bound
#print axioms PierceResidues.Paper.prime_test
#print axioms PierceResidues.Paper.weighted_prime
#print axioms PierceResidues.Paper.tau_mul
#print axioms PierceResidues.Paper.weighted_extend
#print axioms PierceResidues.Paper.recover_grids
#print axioms PierceResidues.Paper.weightedGrids.mono
#print axioms PierceResidues.Paper.comparison_of_large
#print axioms PierceResidues.Paper.main_of_large

-- PierceIntervals
#print axioms PierceResidues.Paper.adjacent_disjoint
#print axioms PierceResidues.Paper.adjacent_union
#print axioms PierceResidues.Paper.hist_union
#print axioms PierceResidues.Paper.product_union
#print axioms PierceResidues.Paper.split_sum
#print axioms PierceResidues.Paper.realLaw_split
#print axioms PierceResidues.Paper.realLaw_bound
#print axioms PierceResidues.Paper.open_cut_mem
#print axioms PierceResidues.Paper.cut_append
#print axioms PierceResidues.Paper.digits_append
#print axioms PierceResidues.Paper.interior_append
#print axioms PierceResidues.Paper.cut_zero
#print axioms PierceResidues.Paper.interior_start
#print axioms PierceResidues.Paper.interior_prior
#print axioms PierceResidues.Paper.interior_scale
#print axioms PierceResidues.Paper.gain_pos
#print axioms PierceResidues.Paper.after_pos
#print axioms PierceResidues.Paper.gain_dvd
#print axioms PierceResidues.Paper.after_dvd
#print axioms PierceResidues.Paper.gain_mul_after
#print axioms PierceResidues.Paper.gain_join
#print axioms PierceResidues.Paper.after_join
#print axioms PierceResidues.Paper.product_grid
#print axioms PierceResidues.Paper.gain_dvd_remainder
#print axioms PierceResidues.Paper.gain_mul_output
#print axioms PierceResidues.Paper.output_open
#print axioms PierceResidues.Paper.tail_digits
#print axioms PierceResidues.Paper.tail_interior
#print axioms PierceResidues.Paper.tail_join
#print axioms PierceResidues.Paper.tail_disjoint
#print axioms PierceResidues.Paper.output_tail

-- PierceRun
#print axioms PierceResidues.Paper.state_join
#print axioms PierceResidues.Paper.prepend_join
#print axioms PierceResidues.Paper.state_valid
#print axioms PierceResidues.Paper.State.prepend_valid
#print axioms PierceResidues.Paper.State.den_prepend
#print axioms PierceResidues.Paper.prefix_join
#print axioms PierceResidues.Paper.openStarts_card
#print axioms PierceResidues.Paper.openStarts_mass
#print axioms PierceResidues.Paper.runGrid_bound
#print axioms PierceResidues.Paper.State.den_pos
#print axioms PierceResidues.Paper.continue_bound
#print axioms PierceResidues.Paper.tail_test
#print axioms PierceResidues.Paper.run_continue
#print axioms PierceResidues.Paper.fresh_continue
#print axioms PierceResidues.Paper.prefix_start
#print axioms PierceResidues.Paper.hybrid_start
#print axioms PierceResidues.Paper.hybrid_local_bound
#print axioms PierceResidues.Paper.hybrid_step

-- PierceOmissions
#print axioms PierceResidues.Paper.inside_run
#print axioms PierceResidues.Paper.discarded_nonneg
#print axioms PierceResidues.Paper.term_discarded
#print axioms PierceResidues.Paper.run_one
#print axioms PierceResidues.Paper.discrepancy_decompose
#print axioms PierceResidues.Paper.dropped_bound
#print axioms PierceResidues.Paper.interiorLaw.loss
#print axioms PierceResidues.Paper.interiorLaw.restore
#print axioms PierceResidues.Paper.interiorLaw.terminate
#print axioms PierceResidues.Paper.realLaw_bound_single
#print axioms PierceResidues.Paper.realLaw_prepend
#print axioms PierceResidues.Paper.hybrid_end
#print axioms PierceResidues.Paper.segment_step
#print axioms PierceResidues.Paper.segment_start
#print axioms PierceResidues.Paper.segment.mono
#print axioms PierceResidues.Paper.segment_chain

-- PierceAtoms
#print axioms PierceResidues.Paper.residue_pos
#print axioms PierceResidues.Paper.residue_coprime
#print axioms PierceResidues.Paper.residue_weight
#print axioms PierceResidues.Paper.word_endpoint
#print axioms PierceResidues.Paper.openWord_sum
#print axioms PierceResidues.Paper.sample_residue
#print axioms PierceResidues.Paper.sample_word
#print axioms PierceResidues.Paper.openWord_sum_all
#print axioms PierceResidues.Paper.run_atoms
#print axioms PierceResidues.Paper.split_filters
#print axioms PierceResidues.Paper.atom_prepend
#print axioms PierceResidues.Paper.fresh_atoms
#print axioms PierceResidues.Paper.pair_identity
#print axioms PierceResidues.Paper.residue_ratio
#print axioms PierceResidues.Paper.residue_admissible
#print axioms PierceResidues.Paper.second_admissible
#print axioms PierceResidues.Paper.modulus_times_gain
#print axioms PierceResidues.Paper.admissible_atom_bound

-- PierceRetain
#print axioms PierceResidues.Paper.value_nonneg
#print axioms PierceResidues.Paper.atomMass_nonneg
#print axioms PierceResidues.Paper.atom_unit
#print axioms PierceResidues.Paper.atom_bound
#print axioms PierceResidues.Paper.atomMass_estimate
#print axioms PierceResidues.Paper.total_nonneg
#print axioms PierceResidues.Paper.total_eq
#print axioms PierceResidues.Paper.total_run
#print axioms PierceResidues.Paper.total_fresh
#print axioms PierceResidues.Paper.Retain.mass
#print axioms PierceResidues.Paper.Retain.omitted
#print axioms PierceResidues.Paper.Retain.drop
#print axioms PierceResidues.Paper.Retain.pair
#print axioms PierceResidues.Paper.atom_constant
#print axioms PierceResidues.Paper.Retain.last

-- PierceComplex
#print axioms PierceResidues.Paper.density_sq
#print axioms PierceResidues.Paper.complex_sampling
#print axioms PierceResidues.Paper.sample_norm
#print axioms PierceResidues.Paper.sample_test
#print axioms PierceResidues.Paper.sample_family
#print axioms PierceResidues.Paper.cost_uniform
#print axioms PierceResidues.Paper.terms_admissible
#print axioms PierceResidues.Paper.coeff_total
#print axioms PierceResidues.Paper.terms_eval
#print axioms PierceResidues.Paper.residue_transfer

-- PierceTilt
#print axioms PierceResidues.Paper.tilt_nonneg
#print axioms PierceResidues.Paper.tilt_zero
#print axioms PierceResidues.Paper.gcdWeight_multiple
#print axioms PierceResidues.Paper.tilt_multiples
#print axioms PierceResidues.Paper.tilt_log
#print axioms PierceResidues.Paper.tilt_step
#print axioms PierceResidues.Paper.tilt_general
#print axioms PierceResidues.Paper.rate_bound
#print axioms PierceResidues.Paper.rate_small
#print axioms PierceResidues.Paper.tilt_small

-- PierceBudget
#print axioms PierceResidues.Paper.moment_product
#print axioms PierceResidues.Paper.gcd_product
#print axioms PierceResidues.Paper.log_gain
#print axioms PierceResidues.Paper.excess_weight
#print axioms PierceResidues.Paper.gain_moment
#print axioms PierceResidues.Paper.gain_budget_arithmetic
#print axioms PierceResidues.Paper.gain_budget
#print axioms PierceResidues.Paper.prefix_loss

-- PierceFixed
#print axioms PierceResidues.Paper.log_slow
#print axioms PierceResidues.Paper.slow_constant
#print axioms PierceResidues.Paper.exp_absorb
#print axioms PierceResidues.Paper.scale_top
#print axioms PierceResidues.Paper.fixed_growth
#print axioms PierceResidues.Paper.gcdRate_nonneg
#print axioms PierceResidues.Paper.fixed_budget

-- PierceCounts
#print axioms PierceResidues.Paper.log_three_quarters
#print axioms PierceResidues.Paper.log_thirteen_tenths
#print axioms PierceResidues.Paper.prob_eq
#print axioms PierceResidues.Paper.prob_indicator
#print axioms PierceResidues.Paper.prob_mono
#print axioms PierceResidues.Paper.prob_union
#print axioms PierceResidues.Paper.prob_left
#print axioms PierceResidues.Paper.prob_right
#print axioms PierceResidues.Paper.count_threshold
#print axioms PierceResidues.Paper.width_nonneg
#print axioms PierceResidues.Paper.lower_loss
#print axioms PierceResidues.Paper.upper_loss
#print axioms PierceResidues.Paper.log_product_upper
#print axioms PierceResidues.Paper.count_split

-- PierceLocal
#print axioms PierceResidues.Paper.loss_counts
#print axioms PierceResidues.Paper.filtered_loss
#print axioms PierceResidues.Paper.sampling_sizes
#print axioms PierceResidues.Paper.retained_sizes
#print axioms PierceResidues.Paper.residuePair.bound
#print axioms PierceResidues.Paper.last_interval
#print axioms PierceResidues.Paper.pairBound.mono
#print axioms PierceResidues.Paper.lastBound.mono

-- PierceScales
#print axioms PierceResidues.Paper.level_eq
#print axioms PierceResidues.Paper.level_add
#print axioms PierceResidues.Paper.level_succ
#print axioms PierceResidues.Paper.level_mul
#print axioms PierceResidues.Paper.level_mono
#print axioms PierceResidues.Paper.level_width
#print axioms PierceResidues.Paper.level_round
#print axioms PierceResidues.Paper.level_cutoff
#print axioms PierceResidues.Paper.sqrt_log_large
#print axioms PierceResidues.Paper.room_eventually
#print axioms PierceResidues.Paper.Room.L_pos
#print axioms PierceResidues.Paper.Room.x_pos
#print axioms PierceResidues.Paper.Room.small
#print axioms PierceResidues.Paper.Room.ratio
#print axioms PierceResidues.Paper.Room.gap_small
#print axioms PierceResidues.Paper.Room.gap_product
#print axioms PierceResidues.Paper.schedule_exists
#print axioms PierceResidues.Paper.Schedule.posD
#print axioms PierceResidues.Paper.Schedule.posA
#print axioms PierceResidues.Paper.Schedule.first_order
#print axioms PierceResidues.Paper.Schedule.order
#print axioms PierceResidues.Paper.Schedule.terminal
#print axioms PierceResidues.Paper.Schedule.width_first
#print axioms PierceResidues.Paper.Schedule.width_pair
#print axioms PierceResidues.Paper.Schedule.width_total
#print axioms PierceResidues.Paper.Schedule.width_final
#print axioms PierceResidues.Paper.Schedule.product_first
#print axioms PierceResidues.Paper.Schedule.product_at
#print axioms PierceResidues.Paper.Schedule.product_pair
#print axioms PierceResidues.Paper.Schedule.product_final
#print axioms PierceResidues.Paper.Schedule.big_scale
#print axioms PierceResidues.Paper.Schedule.close_scale
#print axioms PierceResidues.Paper.Schedule.first_scale
#print axioms PierceResidues.Paper.Schedule.first_length
#print axioms PierceResidues.Paper.Schedule.count_bound

-- PierceCombine
#print axioms PierceResidues.Paper.perStep_pos
#print axioms PierceResidues.Paper.finalRate_pos
#print axioms PierceResidues.Paper.Room.smallLoss
#print axioms PierceResidues.Paper.Room.totalLoss
#print axioms PierceResidues.Paper.Schedule.end_small
#print axioms PierceResidues.Paper.Schedule.firstBound
#print axioms PierceResidues.Paper.Schedule.nextBound
#print axioms PierceResidues.Paper.Schedule.terminalBound
#print axioms PierceResidues.Paper.Schedule.interior
#print axioms PierceResidues.Paper.large_of_local
#print axioms PierceResidues.Paper.comparison_of_local
#print axioms PierceResidues.Paper.main_of_local

-- PierceCoordinates
#print axioms PierceResidues.Paper.unitsAt_all
#print axioms PierceResidues.Paper.phase_eq
#print axioms PierceResidues.Paper.phase_norm
#print axioms PierceResidues.Paper.phase_mul
#print axioms PierceResidues.Paper.phase_conj
#print axioms PierceResidues.Paper.phase_scale
#print axioms PierceResidues.Paper.mem_index
#print axioms PierceResidues.Paper.mem_primitive
#print axioms PierceResidues.Paper.mem_region
#print axioms PierceResidues.Paper.expand_spec
#print axioms PierceResidues.Paper.reduce_mem
#print axioms PierceResidues.Paper.expand_reduce
#print axioms PierceResidues.Paper.expand_inj
#print axioms PierceResidues.Paper.unit_phase_lift
#print axioms PierceResidues.Paper.additive_resolution
#print axioms PierceResidues.Paper.coordinate_pair
#print axioms PierceResidues.Paper.coordinate_overlap
#print axioms PierceResidues.Paper.vector_apply
#print axioms PierceResidues.Paper.inner_vector
#print axioms PierceResidues.Paper.wave_inner
#print axioms PierceResidues.Paper.synthesis_norm

-- PierceDigitMap
#print axioms PierceResidues.Paper.entry_vector
#print axioms PierceResidues.Paper.row_vector
#print axioms PierceResidues.Paper.row_wave
#print axioms PierceResidues.Paper.row_sum
#print axioms PierceResidues.Paper.row_smul
#print axioms PierceResidues.Paper.row_add
#print axioms PierceResidues.Paper.row_zero
#print axioms PierceResidues.Paper.row_sub
#print axioms PierceResidues.Paper.space_ext
#print axioms PierceResidues.Paper.source_dvd
#print axioms PierceResidues.Paper.source_pos
#print axioms PierceResidues.Paper.source_le
#print axioms PierceResidues.Paper.source_mul
#print axioms PierceResidues.Paper.red_unit
#print axioms PierceResidues.Paper.unit_reduction
#print axioms PierceResidues.Paper.preunit_val
#print axioms PierceResidues.Paper.phase_preunit
#print axioms PierceResidues.Paper.multiplier_le
#print axioms PierceResidues.Paper.row_transport
#print axioms PierceResidues.Paper.push_wave

-- PierceBasis
#print axioms PierceResidues.Paper.supports_zero
#print axioms PierceResidues.Paper.Supports.mono
#print axioms PierceResidues.Paper.Supports.smul
#print axioms PierceResidues.Paper.Supports.add
#print axioms PierceResidues.Paper.Supports.sub
#print axioms PierceResidues.Paper.supports_sum
#print axioms PierceResidues.Paper.wave_support
#print axioms PierceResidues.Paper.entry_mem
#print axioms PierceResidues.Paper.Supports.push
#print axioms PierceResidues.Paper.spike_coord
#print axioms PierceResidues.Paper.spike_decomp
#print axioms PierceResidues.Paper.expand_phase
#print axioms PierceResidues.Paper.diagonal_sum
#print axioms PierceResidues.Paper.spike_formula
#print axioms PierceResidues.Paper.wave_induction

-- PierceIsometry
#print axioms PierceResidues.Paper.step_modulus
#print axioms PierceResidues.Paper.push_inner
#print axioms PierceResidues.Paper.push_norm_sq
#print axioms PierceResidues.Paper.push_pair
#print axioms PierceResidues.Paper.push_diagonal
#print axioms PierceResidues.Paper.push_norm

-- PierceWordMap
#print axioms PierceResidues.Paper.step_coprime
#print axioms PierceResidues.Paper.sequenceMap_wave
#print axioms PierceResidues.Paper.sequenceMap_append
#print axioms PierceResidues.Paper.listed_union
#print axioms PierceResidues.Paper.wordMap_union
#print axioms PierceResidues.Paper.Supports.sequence
#print axioms PierceResidues.Paper.Supports.word
#print axioms PierceResidues.Paper.sequence_norm_sq
#print axioms PierceResidues.Paper.word_norm_sq
#print axioms PierceResidues.Paper.wave_base
#print axioms PierceResidues.Paper.uniform_support
#print axioms PierceResidues.Paper.uniform_norm
#print axioms PierceResidues.Paper.coordinate_uniform
#print axioms PierceResidues.Paper.run_phase
#print axioms PierceResidues.Paper.base_run
#print axioms PierceResidues.Paper.word_uniform
#print axioms PierceResidues.Paper.wave_mass
#print axioms PierceResidues.Paper.center_wave
#print axioms PierceResidues.Paper.pair_center

-- PierceRecords
#print axioms PierceResidues.Paper.terms_image
#print axioms PierceResidues.Paper.terms_record
#print axioms PierceResidues.Paper.pair_norm_eq
#print axioms PierceResidues.Paper.deltaSum_empty
#print axioms PierceResidues.Paper.pair_cost_eq
#print axioms PierceResidues.Paper.deltaCost_nonneg
#print axioms PierceResidues.Paper.deltaCost_sum
#print axioms PierceResidues.Paper.deltaCost_smul
#print axioms PierceResidues.Paper.deltaCost_congr
#print axioms PierceResidues.Paper.deltaCost_filter

-- PierceExtract
#print axioms PierceResidues.Paper.cellWeight_one
#print axioms PierceResidues.Paper.cellWeight_mul
#print axioms PierceResidues.Paper.cellWeight_union
#print axioms PierceResidues.Paper.cellPhase_unit
#print axioms PierceResidues.Paper.cellPhase_prod
#print axioms PierceResidues.Paper.hist_bounded
#print axioms PierceResidues.Paper.hist_cut
#print axioms PierceResidues.Paper.hist_orth
#print axioms PierceResidues.Paper.rotation_sum
#print axioms PierceResidues.Paper.allPhases.extract
#print axioms PierceResidues.Paper.allPhases.restrict
#print axioms PierceResidues.Paper.allPhases.extract_all
#print axioms PierceResidues.Paper.extract_bound

-- PierceInventory
#print axioms PierceResidues.Paper.geom_exp
#print axioms PierceResidues.Paper.hist_support
#print axioms PierceResidues.Paper.hist_sum
#print axioms PierceResidues.Paper.geometric_inventory
#print axioms PierceResidues.Paper.inventory
#print axioms PierceResidues.Paper.spacious_eventually
#print axioms PierceResidues.Paper.hist_inventory
#print axioms PierceResidues.Paper.extract_exp

-- PierceRanks
#print axioms PierceResidues.Paper.sum_injected
#print axioms PierceResidues.Paper.position_pos
#print axioms PierceResidues.Paper.position_strict
#print axioms PierceResidues.Paper.positions_bound
#print axioms PierceResidues.Paper.progression_sum
#print axioms PierceResidues.Paper.progression_cost
#print axioms PierceResidues.Paper.progression_total
#print axioms PierceResidues.Paper.period_positive
#print axioms PierceResidues.Paper.true_rival
#print axioms PierceResidues.Paper.rivals_bound

-- PierceTokens
#print axioms PierceResidues.Paper.pieces_sum
#print axioms PierceResidues.Paper.mem_pieces
#print axioms PierceResidues.Paper.pieces_pos
#print axioms PierceResidues.Paper.pieces_harmonic
#print axioms PierceResidues.Paper.charge_pos
#print axioms PierceResidues.Paper.resolved_nonneg
#print axioms PierceResidues.Paper.recover_mem
#print axioms PierceResidues.Paper.charge_resolve
#print axioms PierceResidues.Paper.resolved_witness
#print axioms PierceResidues.Paper.resolved_dvd

-- PierceForward
#print axioms PierceResidues.Paper.trunk_nonneg
#print axioms PierceResidues.Paper.resolved_trunk
#print axioms PierceResidues.Paper.mem_heads
#print axioms PierceResidues.Paper.trunk_split
#print axioms PierceResidues.Paper.eliminate
#print axioms PierceResidues.Paper.trunk_cost
#print axioms PierceResidues.Paper.charged_sum
#print axioms PierceResidues.Paper.forward_major

-- PierceLift
#print axioms PierceResidues.Paper.removals_prod
#print axioms PierceResidues.Paper.removals_length
#print axioms PierceResidues.Paper.removals_mem
#print axioms PierceResidues.Paper.snoc_removals
#print axioms PierceResidues.Paper.snoc_evolve
#print axioms PierceResidues.Paper.snoc_charge
#print axioms PierceResidues.Paper.lifted_affine
#print axioms PierceResidues.Paper.evolve_formula
#print axioms PierceResidues.Paper.evolve_mod
#print axioms PierceResidues.Paper.evolve_unique
#print axioms PierceResidues.Paper.valid_drop

-- PierceBackward
#print axioms PierceResidues.Paper.removal_den
#print axioms PierceResidues.Paper.rank_sum

-- PiercePeriods
#print axioms PierceResidues.Paper.cycle_class
#print axioms PierceResidues.Paper.cycle_test
#print axioms PierceResidues.Paper.cycle_complete
#print axioms PierceResidues.Paper.cycle_overlap
#print axioms PierceResidues.Paper.cycle_norm
#print axioms PierceResidues.Paper.charge_mod
#print axioms PierceResidues.Paper.origin_spec
#print axioms PierceResidues.Paper.invoice_sum
#print axioms PierceResidues.Paper.major_sum
#print axioms PierceResidues.Paper.invoice_total

-- PierceInitialNorm
#print axioms PierceResidues.Paper.weight_sq
#print axioms PierceResidues.Paper.divisorCost_pos
#print axioms PierceResidues.Paper.present_bound
#print axioms PierceResidues.Paper.density_reverse
#print axioms PierceResidues.Paper.fixed_removals
#print axioms PierceResidues.Paper.prefix_sq
#print axioms PierceResidues.Paper.prefix_bound

-- PierceEarly
#print axioms PierceResidues.Paper.coarsen
#print axioms PierceResidues.Paper.listed_inj
#print axioms PierceResidues.Paper.listed_tau
#print axioms PierceResidues.Paper.listed_length
#print axioms PierceResidues.Paper.initial_norm

-- PierceEuler
#print axioms PierceResidues.Paper.zero_off
#print axioms PierceResidues.Paper.prod_factors
#print axioms PierceResidues.Paper.real_factor_prod
#print axioms PierceResidues.Paper.finite_euler
#print axioms PierceResidues.Paper.euler_exp
#print axioms PierceResidues.Paper.geom_double
#print axioms PierceResidues.Paper.factor_count
#print axioms PierceResidues.Paper.smooth_primes
#print axioms PierceResidues.Paper.factorial_harmonic
#print axioms PierceResidues.Paper.prime_harmonic
#print axioms PierceResidues.Paper.mem_smallPrimes
#print axioms PierceResidues.Paper.initial_euler

-- PierceOmega
#print axioms PierceResidues.Paper.copies_mono
#print axioms PierceResidues.Paper.copies_Ioc
#print axioms PierceResidues.Paper.copies_prod
#print axioms PierceResidues.Paper.copies_moment
#print axioms PierceResidues.Paper.copies_tail
#print axioms PierceResidues.Paper.usable_moment
#print axioms PierceResidues.Paper.usable_bound
#print axioms PierceResidues.Paper.usable_exp

-- PierceLargePrimes
#print axioms PierceResidues.Paper.eligible_dvd
#print axioms PierceResidues.Paper.sum_copies
#print axioms PierceResidues.Paper.log_one_plus
#print axioms PierceResidues.Paper.power_log
#print axioms PierceResidues.Paper.slow_product
#print axioms PierceResidues.Paper.prime_threshold
#print axioms PierceResidues.Paper.large_prime_cost
#print axioms PierceResidues.Paper.eligible_cost

-- PierceRegular
#print axioms PierceResidues.Paper.regular_dvd
#print axioms PierceResidues.Paper.squarefree_choice
#print axioms PierceResidues.Paper.inverse_square_tail
#print axioms PierceResidues.Paper.harmonic_multiples
#print axioms PierceResidues.Paper.square_cost
#print axioms PierceResidues.Paper.sum_exclude
#print axioms PierceResidues.Paper.regular_cost

-- PierceSeparation
#print axioms PierceResidues.Paper.reduce_pair
#print axioms PierceResidues.Paper.ReducedPair.flip
#print axioms PierceResidues.Paper.ReducedPair.left
#print axioms PierceResidues.Paper.ReducedPair.short
#print axioms PierceResidues.Paper.Projector.pos
#print axioms PierceResidues.Paper.log_dvd
#print axioms PierceResidues.Paper.wide_projection
#print axioms PierceResidues.Paper.gap_cost
#print axioms PierceResidues.Paper.close_projection
#print axioms PierceResidues.Paper.ratio_mul
#print axioms PierceResidues.Paper.ratio_unit
#print axioms PierceResidues.Paper.ratio_compatible

-- PierceRows
#print axioms PierceResidues.Paper.powerRow_nonneg
#print axioms PierceResidues.Paper.pairing_symm
#print axioms PierceResidues.Paper.norm_pairing
#print axioms PierceResidues.Paper.powerRow_smul
#print axioms PierceResidues.Paper.pairing_smul
#print axioms PierceResidues.Paper.power_total
#print axioms PierceResidues.Paper.kick_eval
#print axioms PierceResidues.Paper.kick_twisted
#print axioms PierceResidues.Paper.kick_smul
#print axioms PierceResidues.Paper.kick_sum
#print axioms PierceResidues.Paper.transport_row
#print axioms PierceResidues.Paper.kick_power
#print axioms PierceResidues.Paper.sliceRow_eq
#print axioms PierceResidues.Paper.sliceRow_smul
#print axioms PierceResidues.Paper.sliceRow_sum
#print axioms PierceResidues.Paper.powerRow_sum
#print axioms PierceResidues.Paper.powerRow_weighted

-- PierceRouted
#print axioms PierceResidues.Paper.kick_pair
#print axioms PierceResidues.Paper.phased_smul
#print axioms PierceResidues.Paper.phased_kick
#print axioms PierceResidues.Paper.phased_sum
#print axioms PierceResidues.Paper.descend
#print axioms PierceResidues.Paper.last_phase
#print axioms PierceResidues.Paper.phase_descend
#print axioms PierceResidues.Paper.replace_last
#print axioms PierceResidues.Paper.wide_pairing
#print axioms PierceResidues.Paper.close_pairing

-- PierceScale
#print axioms PierceResidues.Paper.growth_pos
#print axioms PierceResidues.Paper.growth_le
#print axioms PierceResidues.Paper.growth_mul
#print axioms PierceResidues.Paper.growth_div
#print axioms PierceResidues.Paper.growth_pow
#print axioms PierceResidues.Paper.growth_sqrt
#print axioms PierceResidues.Paper.growth_one
#print axioms PierceResidues.Paper.growth_log
#print axioms PierceResidues.Paper.log_growth
#print axioms PierceResidues.Paper.growth_lower
#print axioms PierceResidues.Paper.growth_inv
#print axioms PierceResidues.Paper.growth_zero
#print axioms PierceResidues.Paper.Tiny.gamma_pos
#print axioms PierceResidues.Paper.Tiny.rho_pos
#print axioms PierceResidues.Paper.Tiny.rho_le
#print axioms PierceResidues.Paper.Tiny.gamma_le
#print axioms PierceResidues.Paper.Tiny.sizes
#print axioms PierceResidues.Paper.uniform_tau
#print axioms PierceResidues.Paper.uniform_phi
#print axioms PierceResidues.Paper.scale_eventually
#print axioms PierceResidues.Paper.Scale.time
#print axioms PierceResidues.Paper.Scale.small_loss
#print axioms PierceResidues.Paper.Scale.big
#print axioms PierceResidues.Paper.Scale.mono

-- PiercePacket
#print axioms PierceResidues.Paper.subset_size
#print axioms PierceResidues.Paper.mod_count
#print axioms PierceResidues.Paper.Packet.positive
#print axioms PierceResidues.Paper.Packet.top
#print axioms PierceResidues.Paper.Packet.test
#print axioms PierceResidues.Paper.Packet.nonneg
#print axioms PierceResidues.Paper.Packet.sum_le
#print axioms PierceResidues.Paper.Packet.sum_mod
#print axioms PierceResidues.Paper.Packet.sum_divisible
#print axioms PierceResidues.Paper.Packet.class_weight
#print axioms PierceResidues.Paper.Packet.routes
#print axioms PierceResidues.Paper.Packet.sum_routes
#print axioms PierceResidues.Paper.Packet.gcd_weight

-- PiercePacketSum
#print axioms PierceResidues.Paper.sum_source
#print axioms PierceResidues.Paper.Packet.rowPart_sum
#print axioms PierceResidues.Paper.Packet.byGcd_energy
#print axioms PierceResidues.Paper.Packet.row_energy
#print axioms PierceResidues.Paper.Packet.op_row
#print axioms PierceResidues.Paper.Packet.sum_shift
#print axioms PierceResidues.Paper.Packet.energy
#print axioms PierceResidues.Paper.Packet.basic
#print axioms PierceResidues.Paper.Packet.parts_sum
#print axioms PierceResidues.Paper.Packet.parts_energy

-- PierceTarget
#print axioms PierceResidues.Paper.stablePhase.down
#print axioms PierceResidues.Paper.fraction_stable
#print axioms PierceResidues.Paper.zero_stable
#print axioms PierceResidues.Paper.mem_targets
#print axioms PierceResidues.Paper.targets_count
#print axioms PierceResidues.Paper.phase_index_mul
#print axioms PierceResidues.Paper.phase_index_mod
#print axioms PierceResidues.Paper.kick_slice
#print axioms PierceResidues.Paper.slice_contract
#print axioms PierceResidues.Paper.phase_price

-- PierceSliceSum
#print axioms PierceResidues.Paper.sliceBudget_nonneg
#print axioms PierceResidues.Paper.totient_decay
#print axioms PierceResidues.Paper.slice_charge
#print axioms PierceResidues.Paper.Packet.slice_row
#print axioms PierceResidues.Paper.Packet.budget_mean
#print axioms PierceResidues.Paper.Packet.projection

-- PiercePrices
#print axioms PierceResidues.Paper.sliceCost_nonneg
#print axioms PierceResidues.Paper.survey_nonneg
#print axioms PierceResidues.Paper.survey_zero
#print axioms PierceResidues.Paper.survey_ratio
#print axioms PierceResidues.Paper.ratios_count
#print axioms PierceResidues.Paper.Scale.add_growth
#print axioms PierceResidues.Paper.survey_packet
#print axioms PierceResidues.Paper.previous_count

-- PiercePrior
#print axioms PierceResidues.Paper.plus_previous
#print axioms PierceResidues.Paper.Packet.parts_plus
#print axioms PierceResidues.Paper.Packet.parts_phased
#print axioms PierceResidues.Paper.Packet.prior
#print axioms PierceResidues.Paper.Blend.row_bound
#print axioms PierceResidues.Paper.Blend.sum_bound
#print axioms PierceResidues.Paper.Blend.row_total
#print axioms PierceResidues.Paper.Blend.survey_sum
#print axioms PierceResidues.Paper.Blend.prior

-- PierceLast
#print axioms PierceResidues.Paper.account_nonneg
#print axioms PierceResidues.Paper.account_ge
#print axioms PierceResidues.Paper.account_max
#print axioms PierceResidues.Paper.kick_estimate
#print axioms PierceResidues.Paper.pairing_sum_left
#print axioms PierceResidues.Paper.project_pair

-- PierceLeads
#print axioms PierceResidues.Paper.Leads.active_count
#print axioms PierceResidues.Paper.Leads.price_nonneg
#print axioms PierceResidues.Paper.Leads.price_square
#print axioms PierceResidues.Paper.Leads.price_total

-- PierceDistinct
#print axioms PierceResidues.Paper.cs_growth
#print axioms PierceResidues.Paper.Leads.cross_nonneg
#print axioms PierceResidues.Paper.Leads.absent_left
#print axioms PierceResidues.Paper.Leads.absent_right
#print axioms PierceResidues.Paper.Leads.split
#print axioms PierceResidues.Paper.Leads.costs
#print axioms PierceResidues.Paper.Leads.single
#print axioms PierceResidues.Paper.Leads.cross_sum
#print axioms PierceResidues.Paper.Leads.distinct

-- PierceMoments
#print axioms PierceResidues.Paper.moments_eventually
#print axioms PierceResidues.Paper.maxBits_bound
#print axioms PierceResidues.Paper.maxBits_room
#print axioms PierceResidues.Paper.choose_order
#print axioms PierceResidues.Paper.log_rank

-- PierceLevel
#print axioms PierceResidues.Paper.threshold_pos
#print axioms PierceResidues.Paper.order_rank
#print axioms PierceResidues.Paper.residue_factor
#print axioms PierceResidues.Paper.alphabet_card
#print axioms PierceResidues.Paper.coset_bound

-- PierceAttenuation
#print axioms PierceResidues.Paper.density_factor
#print axioms PierceResidues.Paper.diagonal_factor
#print axioms PierceResidues.Paper.economical_sq
#print axioms PierceResidues.Paper.threshold_sq
#print axioms PierceResidues.Paper.small_numeric
#print axioms PierceResidues.Paper.large_numeric

-- PierceSpectral
#print axioms PierceResidues.Paper.rate_bound_nonneg
#print axioms PierceResidues.Paper.two_energy

-- PierceAlphabet
#print axioms PierceResidues.Paper.Packet.gcd_left
#print axioms PierceResidues.Paper.Packet.gcd_coprime
#print axioms PierceResidues.Paper.Packet.reduced_pos
#print axioms PierceResidues.Paper.Packet.width_bound
#print axioms PierceResidues.Paper.Packet.width_large
#print axioms PierceResidues.Paper.Packet.economy

-- PierceBlocks
#print axioms PierceResidues.Paper.Packet.piece_sum
#print axioms PierceResidues.Paper.Packet.piece_zero
#print axioms PierceResidues.Paper.Packet.piece_absent
#print axioms PierceResidues.Paper.Packet.piece_parts
#print axioms PierceResidues.Paper.Packet.piece_scaled
#print axioms PierceResidues.Paper.Packet.scaled_consecutive

-- PiercePath
#print axioms PierceResidues.Paper.toll_nonneg
#print axioms PierceResidues.Paper.quotient_pos
#print axioms PierceResidues.Paper.Packet.path_cost

-- PierceColumns
#print axioms PierceResidues.Paper.sum_toll
#print axioms PierceResidues.Paper.Packet.column_nonneg
#print axioms PierceResidues.Paper.Packet.column_total
#print axioms PierceResidues.Paper.Packet.channels_dvd
#print axioms PierceResidues.Paper.Packet.first_sum
#print axioms PierceResidues.Paper.Packet.second_sum
#print axioms PierceResidues.Paper.Packet.minus_high

-- PierceSigns
#print axioms PierceResidues.Paper.Packet.large_digit
#print axioms PierceResidues.Paper.Packet.small_digit
#print axioms PierceResidues.Paper.Packet.signs_plus
#print axioms PierceResidues.Paper.Packet.signs_minus

-- PierceMask
#print axioms PierceResidues.Paper.power_captures
#print axioms PierceResidues.Paper.Weight.coprime
#print axioms PierceResidues.Paper.mask_norm
#print axioms PierceResidues.Paper.mask_capture
#print axioms PierceResidues.Paper.sieveCoeff_bound
#print axioms PierceResidues.Paper.sieve_recover
#print axioms PierceResidues.Paper.sieve_gcd

-- PierceLocalMean
#print axioms PierceResidues.Paper.full_mul_count
#print axioms PierceResidues.Paper.full_coprime_average
#print axioms PierceResidues.Paper.full_gcd_mean
#print axioms PierceResidues.Paper.full_gcd_cap
#print axioms PierceResidues.Paper.awayPart_dvd
#print axioms PierceResidues.Paper.awayPart_iff
#print axioms PierceResidues.Paper.sieveMean_bound

-- PierceSmooth
#print axioms PierceResidues.Paper.slope_zero
#print axioms PierceResidues.Paper.slope_mul
#print axioms PierceResidues.Paper.slope_prod
#print axioms PierceResidues.Paper.slope_small
#print axioms PierceResidues.Paper.geom_four
#print axioms PierceResidues.Paper.slope_rates
#print axioms PierceResidues.Paper.slope_sum
#print axioms PierceResidues.Paper.sieve_tilt

-- PierceAbel
#print axioms PierceResidues.Paper.line_initial
#print axioms PierceResidues.Paper.abel_limit
#print axioms PierceResidues.Paper.line_abel

-- PierceLines
#print axioms PierceResidues.Paper.unitLine.coprime
#print axioms PierceResidues.Paper.unitLine_mul
#print axioms PierceResidues.Paper.classMass_nonneg
#print axioms PierceResidues.Paper.unitLine_abel
#print axioms PierceResidues.Paper.multiples_bound
#print axioms PierceResidues.Paper.classMass_total

-- PierceLineBounds
#print axioms PierceResidues.Paper.binMass_nonneg
#print axioms PierceResidues.Paper.binMass_top
#print axioms PierceResidues.Paper.line_crude
#print axioms PierceResidues.Paper.line_small
#print axioms PierceResidues.Paper.line_large
#print axioms PierceResidues.Paper.line_cost

-- PierceSieve
#print axioms PierceResidues.Paper.rawMass_eq
#print axioms PierceResidues.Paper.rawMass_error
#print axioms PierceResidues.Paper.rawMass_total

-- PierceSlots
#print axioms PierceResidues.Paper.Slot.mass_pos
#print axioms PierceResidues.Paper.Slot.nonneg
#print axioms PierceResidues.Paper.Slot.sum_w
#print axioms PierceResidues.Paper.Slot.positive
#print axioms PierceResidues.Paper.Slot.top
#print axioms PierceResidues.Paper.Slot.cap
#print axioms PierceResidues.Paper.Slot.discard
#print axioms PierceResidues.Paper.sieve_eventually

-- PierceShare
#print axioms PierceResidues.Paper.portion_pos
#print axioms PierceResidues.Paper.portion_nonneg
#print axioms PierceResidues.Paper.share_pos
#print axioms PierceResidues.Paper.share_nonneg
#print axioms PierceResidues.Paper.share_eq
#print axioms PierceResidues.Paper.share_sum
#print axioms PierceResidues.Paper.SieveScale.portion_cost
#print axioms PierceResidues.Paper.SieveScale.share_cost
#print axioms PierceResidues.Paper.SieveScale.sieve_loss
#print axioms PierceResidues.Paper.normalized_sieve

-- PierceAdmit
#print axioms PierceResidues.Paper.route_links
#print axioms PierceResidues.Paper.route_multiple
#print axioms PierceResidues.Paper.route_tests
#print axioms PierceResidues.Paper.route_of_tests
#print axioms PierceResidues.Paper.slotFactor_norm
#print axioms PierceResidues.Paper.slotFactor_zero
#print axioms PierceResidues.Paper.slotFactor_eq

-- PierceReindex
#print axioms PierceResidues.Paper.orbit_bound
#print axioms PierceResidues.Paper.links.cop
#print axioms PierceResidues.Paper.kick_orbit
#print axioms PierceResidues.Paper.Slot.term_eq
#print axioms PierceResidues.Paper.Slot.term_exit

-- PierceUnitSum
#print axioms PierceResidues.Paper.orbit_sum
#print axioms PierceResidues.Paper.Slot.unitWeight_eq
#print axioms PierceResidues.Paper.Slot.unit_sum
#print axioms PierceResidues.Paper.Slot.unit_absent
#print axioms PierceResidues.Paper.unit_sieve

-- PierceIdeal
#print axioms PierceResidues.Paper.symbol_bound
#print axioms PierceResidues.Paper.symbol_active
#print axioms PierceResidues.Paper.symbol_absent
#print axioms PierceResidues.Paper.powerRow_zero
#print axioms PierceResidues.Paper.orbit_energy
#print axioms PierceResidues.Paper.Slot.block_error

-- PierceRestrict
#print axioms PierceResidues.Paper.row_restrict
#print axioms PierceResidues.Paper.norm_restrict
#print axioms PierceResidues.Paper.restrict_complement
#print axioms PierceResidues.Paper.row_bottom
#print axioms PierceResidues.Paper.bottom_split
#print axioms PierceResidues.Paper.bottom_norm
#print axioms PierceResidues.Paper.bottom_fixed
#print axioms PierceResidues.Paper.row_out
#print axioms PierceResidues.Paper.row_iff
#print axioms PierceResidues.Paper.bottom_bounded
#print axioms PierceResidues.Paper.noMass.restrict
#print axioms PierceResidues.Paper.noMass.smul
#print axioms PierceResidues.Paper.noMass.sub
#print axioms PierceResidues.Paper.noMass_sum

-- PierceMatrix
#print axioms PierceResidues.Paper.divisor_columns
#print axioms PierceResidues.Paper.low_matrix
#print axioms PierceResidues.Paper.rowSum_sq
#print axioms PierceResidues.Paper.phase_power

-- PierceModel
#print axioms PierceResidues.Paper.sum_reverse
#print axioms PierceResidues.Paper.model_row
#print axioms PierceResidues.Paper.model_centered
#print axioms PierceResidues.Paper.model_pieces
#print axioms PierceResidues.Paper.model_block
#print axioms PierceResidues.Paper.model_norm
#print axioms PierceResidues.Paper.ideal_parts
#print axioms PierceResidues.Paper.symbol_high
#print axioms PierceResidues.Paper.ideal_high

-- PierceBinError
#print axioms PierceResidues.Paper.Slot.weighted_norm
#print axioms PierceResidues.Paper.Slot.collect_row
#print axioms PierceResidues.Paper.Slot.full_row
#print axioms PierceResidues.Paper.Slot.full_error
#print axioms PierceResidues.Paper.Slot.sum_both
#print axioms PierceResidues.Paper.Slot.fits_weighted
#print axioms PierceResidues.Paper.Slot.mean_bound

-- PierceReject
#print axioms PierceResidues.Paper.Slot.low_gcd
#print axioms PierceResidues.Paper.Slot.rejected_row
#print axioms PierceResidues.Paper.Slot.rejected_norm
#print axioms PierceResidues.Paper.Slot.low_error

-- PierceSignal
#print axioms PierceResidues.Paper.root_power
#print axioms PierceResidues.Paper.root_primitive
#print axioms PierceResidues.Paper.asNat_unit
#print axioms PierceResidues.Paper.asNat_sum
#print axioms PierceResidues.Paper.signal_eq
#print axioms PierceResidues.Paper.cap_norm
#print axioms PierceResidues.Paper.capRow.as_nat
#print axioms PierceResidues.Paper.asNat_power
#print axioms PierceResidues.Paper.noMass.nat_zero

-- PierceIdealRun
#print axioms PierceResidues.Paper.Ideal.bound
#print axioms PierceResidues.Paper.asNat_phased
#print axioms PierceResidues.Paper.amps_eq
#print axioms PierceResidues.Paper.amps_value
#print axioms PierceResidues.Paper.ideal_decay
#print axioms PierceResidues.Paper.ideal_range

-- PierceMajor
#print axioms PierceResidues.Paper.baseMajor_eq
#print axioms PierceResidues.Paper.baseMajor_mult
#print axioms PierceResidues.Paper.profile_mult
#print axioms PierceResidues.Paper.profile_next
#print axioms PierceResidues.Paper.profile_nonneg
#print axioms PierceResidues.Paper.profile_mono
#print axioms PierceResidues.Paper.profile_one
#print axioms PierceResidues.Paper.profile_ge
#print axioms PierceResidues.Paper.profile_pow
#print axioms PierceResidues.Paper.profile_prime
#print axioms PierceResidues.Paper.profile_factor

-- PierceMajorPrimes
#print axioms PierceResidues.Paper.profileSeries_nonneg
#print axioms PierceResidues.Paper.profileTail_nonneg
#print axioms PierceResidues.Paper.profileSeries_sum
#print axioms PierceResidues.Paper.profile_higher
#print axioms PierceResidues.Paper.sqrt_split
#print axioms PierceResidues.Paper.profile_first
#print axioms PierceResidues.Paper.premium_nonneg
#print axioms PierceResidues.Paper.profileTerm_zero
#print axioms PierceResidues.Paper.premium_bound

-- PierceProfile
#print axioms PierceResidues.Paper.premium_sum
#print axioms PierceResidues.Paper.profile_moment
#print axioms PierceResidues.Paper.profile_total
#print axioms PierceResidues.Paper.poly_pos
#print axioms PierceResidues.Paper.poly_mul
#print axioms PierceResidues.Paper.poly_le
#print axioms PierceResidues.Paper.poly_one
#print axioms PierceResidues.Paper.poly_nat
#print axioms PierceResidues.Paper.poly_constant
#print axioms PierceResidues.Paper.profile_scale
#print axioms PierceResidues.Paper.envelope.row_bound
#print axioms PierceResidues.Paper.envelope.norm

-- PierceProduct
#print axioms PierceResidues.Paper.bounded.mono
#print axioms PierceResidues.Paper.Scale.pow_cost
#print axioms PierceResidues.Paper.Scale.poly_cost
#print axioms PierceResidues.Paper.Scale.cheap_const
#print axioms PierceResidues.Paper.envelope.profile_zero
#print axioms PierceResidues.Paper.ideal_bound
#print axioms PierceResidues.Paper.idealRun_linear
#print axioms PierceResidues.Paper.idealRun_prepend
#print axioms PierceResidues.Paper.speed.smul
#print axioms PierceResidues.Paper.speed.sub
#print axioms PierceResidues.Paper.speed.sum

-- PiercePristine
#print axioms PierceResidues.Paper.Pristine.now
#print axioms PierceResidues.Paper.Pristine.sharp
#print axioms PierceResidues.Paper.Defect.now
#print axioms PierceResidues.Paper.LowFit.now
#print axioms PierceResidues.Paper.envelope.smul
#print axioms PierceResidues.Paper.ideal_smul
#print axioms PierceResidues.Paper.Pristine.next
#print axioms PierceResidues.Paper.Defect.zero
#print axioms PierceResidues.Paper.LowFit.start

-- PiercePerturb
#print axioms PierceResidues.Paper.noMass.packet
#print axioms PierceResidues.Paper.small_perturbation
#print axioms PierceResidues.Paper.Defect.advance
#print axioms PierceResidues.Paper.LowFit.advance
#print axioms PierceResidues.Paper.Slot.step_low

-- PierceAggregate
#print axioms PierceResidues.Paper.seedSize_sum
#print axioms PierceResidues.Paper.idealRun_sum
#print axioms PierceResidues.Paper.envelope.sum
#print axioms PierceResidues.Paper.envelope.mono
#print axioms PierceResidues.Paper.LowFit.sum
#print axioms PierceResidues.Paper.LowFit.average
#print axioms PierceResidues.Paper.LowFit.zero

-- PierceEdges
#print axioms PierceResidues.Paper.div_base
#print axioms PierceResidues.Paper.residual_pos
#print axioms PierceResidues.Paper.residual_dvd
#print axioms PierceResidues.Paper.Edge.dvd
#print axioms PierceResidues.Paper.Edge.factor
#print axioms PierceResidues.Paper.Edge.cap
#print axioms PierceResidues.Paper.Edge.positive
#print axioms PierceResidues.Paper.Edge.finish
#print axioms PierceResidues.Paper.Edge.divide
#print axioms PierceResidues.Paper.Edge.prob_nonneg
#print axioms PierceResidues.Paper.cuts_prob
#print axioms PierceResidues.Paper.cuts_cost
#print axioms PierceResidues.Paper.cuts_card
#print axioms PierceResidues.Paper.flow_nonneg
#print axioms PierceResidues.Paper.flow_total
#print axioms PierceResidues.Paper.edge_cost
#print axioms PierceResidues.Paper.edge_count

-- PierceWindow
#print axioms PierceResidues.Paper.Window.unique
#print axioms PierceResidues.Paper.Window.start_eq
#print axioms PierceResidues.Paper.Window.start_le
#print axioms PierceResidues.Paper.Window.mem_use
#print axioms PierceResidues.Paper.Window.pulse_le
#print axioms PierceResidues.Paper.Window.coeff_eq
#print axioms PierceResidues.Paper.Window.coeff_le
#print axioms PierceResidues.Paper.Window.disjoint
#print axioms PierceResidues.Paper.Window.blend

-- PierceMove
#print axioms PierceResidues.Paper.Edge.part_le
#print axioms PierceResidues.Paper.Edge.fits
#print axioms PierceResidues.Paper.Edge.selection
#print axioms PierceResidues.Paper.Window.scalar_le
#print axioms PierceResidues.Paper.Window.single_out
#print axioms PierceResidues.Paper.Window.move_eq
#print axioms PierceResidues.Paper.Window.move_sum

-- PierceFrame
#print axioms PierceResidues.Paper.Window.init_bound
#print axioms PierceResidues.Paper.Window.move_add
#print axioms PierceResidues.Paper.Window.move_mass
#print axioms PierceResidues.Paper.Window.frame_speed
#print axioms PierceResidues.Paper.Window.move_bottom
#print axioms PierceResidues.Paper.Window.move_low

-- PierceLowRun
#print axioms PierceResidues.Paper.drift_pos
#print axioms PierceResidues.Paper.drift_sum
#print axioms PierceResidues.Paper.Window.frame_low
#print axioms PierceResidues.Paper.envelope.bottom
#print axioms PierceResidues.Paper.LowFit.split_bottom

-- PierceNarrow
#print axioms PierceResidues.Paper.log_source_total
#print axioms PierceResidues.Paper.bounded.sum
#print axioms PierceResidues.Paper.bounded.smul
#print axioms PierceResidues.Paper.bounded.move_digit
#print axioms PierceResidues.Paper.Packet.op_size
#print axioms PierceResidues.Paper.Packet.tight_row
#print axioms PierceResidues.Paper.Packet.tight

-- PierceExit
#print axioms PierceResidues.Paper.count_divisible
#print axioms PierceResidues.Paper.Window.exit_row
#print axioms PierceResidues.Paper.Window.exit_bound
#print axioms PierceResidues.Paper.Window.exit_profile

-- PiercePeak
#print axioms PierceResidues.Paper.maximizing_le
#print axioms PierceResidues.Paper.peak_bound
#print axioms PierceResidues.Paper.peak_pos
#print axioms PierceResidues.Paper.budget_pos
#print axioms PierceResidues.Paper.budget_bound
#print axioms PierceResidues.Paper.budget_add
#print axioms PierceResidues.Paper.budget_sub
#print axioms PierceResidues.Paper.Blend.vector
#print axioms PierceResidues.Paper.Window.below
#print axioms PierceResidues.Paper.Window.output_base
#print axioms PierceResidues.Paper.Window.move_basic
#print axioms PierceResidues.Paper.Window.move_tight
#print axioms PierceResidues.Paper.Window.outcome
#print axioms PierceResidues.Paper.Window.advance_basic
#print axioms PierceResidues.Paper.Window.advance_tight

-- PierceLayer
#print axioms PierceResidues.Paper.Layer.mono
#print axioms PierceResidues.Paper.Layer.norm
#print axioms PierceResidues.Paper.pointOne_nonneg
#print axioms PierceResidues.Paper.pointOne_convolve
#print axioms PierceResidues.Paper.Layer.up
#print axioms PierceResidues.Paper.Window.advance_size
#print axioms PierceResidues.Paper.Window.advance_layer
#print axioms PierceResidues.Paper.Window.advance_profile
#print axioms PierceResidues.Paper.Window.init_point

-- PierceSplitRun
#print axioms PierceResidues.Paper.Window.advance_add
#print axioms PierceResidues.Paper.Window.advance_neg
#print axioms PierceResidues.Paper.Window.advance_sub
#print axioms PierceResidues.Paper.Window.split_signs
#print axioms PierceResidues.Paper.Window.split_high
#print axioms PierceResidues.Paper.Window.frame_sub
#print axioms PierceResidues.Paper.Window.frame_plus
#print axioms PierceResidues.Paper.Window.prior
#print axioms PierceResidues.Paper.Window.following
#print axioms PierceResidues.Paper.Window.high_pair

-- PiercePaths
#print axioms PierceResidues.Paper.Steps.link
#print axioms PierceResidues.Paper.steps_sum
#print axioms PierceResidues.Paper.steps_cost
#print axioms PierceResidues.Paper.Window.move_over
#print axioms PierceResidues.Paper.Window.high_total

-- PierceConditions
#print axioms PierceResidues.Paper.order_eventually
#print axioms PierceResidues.Paper.OrderScale.largeT
#print axioms PierceResidues.Paper.OrderScale.cost
#print axioms PierceResidues.Paper.OrderScale.cst
#print axioms PierceResidues.Paper.OrderScale.grow
#print axioms PierceResidues.Paper.OrderScale.ending_factor
#print axioms PierceResidues.Paper.OrderScale.absorb_error

-- PierceOffDiag
#print axioms PierceResidues.Paper.inner_rows
#print axioms PierceResidues.Paper.finite_cross
#print axioms PierceResidues.Paper.Window.penalty_pos
#print axioms PierceResidues.Paper.Window.penalty_total
#print axioms PierceResidues.Paper.Window.last_row
#print axioms PierceResidues.Paper.Window.different

-- PierceSelected
#print axioms PierceResidues.Paper.factor_mem
#print axioms PierceResidues.Paper.selected_sum
#print axioms PierceResidues.Paper.real_to_complex
#print axioms PierceResidues.Paper.dotState_atom
#print axioms PierceResidues.Paper.dotState_sub
#print axioms PierceResidues.Paper.dotState_bound
#print axioms PierceResidues.Paper.weightedState_eq

-- PierceBlend
#print axioms PierceResidues.Paper.gather
#print axioms PierceResidues.Paper.Window.single_form
#print axioms PierceResidues.Paper.Window.single_sum
#print axioms PierceResidues.Paper.Window.blend_at
#print axioms PierceResidues.Paper.Window.blend_total
#print axioms PierceResidues.Paper.Window.blend_form

-- PierceRange
#print axioms PierceResidues.Paper.Supports.restrict
#print axioms PierceResidues.Paper.confined.test
#print axioms PierceResidues.Paper.weightedState_gcd
#print axioms PierceResidues.Paper.Window.single_support
#print axioms PierceResidues.Paper.Window.advance_support
#print axioms PierceResidues.Paper.Window.frame_support
#print axioms PierceResidues.Paper.Window.advance_out
#print axioms PierceResidues.Paper.Window.frame_out
#print axioms PierceResidues.Paper.Window.frame_peak
#print axioms PierceResidues.Paper.Window.advance_peak

-- PierceEqual
#print axioms PierceResidues.Paper.Window.pulse_sq
#print axioms PierceResidues.Paper.Window.equal_energy
#print axioms PierceResidues.Paper.Window.equal_total

-- PierceGap
#print axioms PierceResidues.Paper.subtractVec_zero
#print axioms PierceResidues.Paper.subtractVec_eq
#print axioms PierceResidues.Paper.Window.gap_eq
#print axioms PierceResidues.Paper.Window.missed_bound
#print axioms PierceResidues.Paper.Window.gap_bound
#print axioms PierceResidues.Paper.Window.corrected
#print axioms PierceResidues.Paper.Window.fee_nonneg
#print axioms PierceResidues.Paper.Window.fee_eq
#print axioms PierceResidues.Paper.Window.recurrence

-- PiercePrepare
#print axioms PierceResidues.Paper.volume_pos
#print axioms PierceResidues.Paper.Start.simple
#print axioms PierceResidues.Paper.Start.nonneg
#print axioms PierceResidues.Paper.Start.seed
#print axioms PierceResidues.Paper.Window.prepare

-- PierceDeparture
#print axioms PierceResidues.Paper.OrderScale.exit_cost
#print axioms PierceResidues.Paper.Start.defect
#print axioms PierceResidues.Paper.Window.departure

-- PierceExpel
#print axioms PierceResidues.Paper.Window.remove_cost
#print axioms PierceResidues.Paper.Window.gap_price

-- PierceTotalFee
#print axioms PierceResidues.Paper.OrderScale.rate_one
#print axioms PierceResidues.Paper.OrderScale.rate_two
#print axioms PierceResidues.Paper.OrderScale.rate_three
#print axioms PierceResidues.Paper.Window.fee_bound
#print axioms PierceResidues.Paper.Window.iter_price

-- PierceIterate
#print axioms PierceResidues.Paper.Window.bill_pos
#print axioms PierceResidues.Paper.Window.bill_init
#print axioms PierceResidues.Paper.Window.bill_step
#print axioms PierceResidues.Paper.Window.upper_order

-- PierceRunCost
#print axioms PierceResidues.Paper.Window.initial_cost
#print axioms PierceResidues.Paper.Window.order_cost
#print axioms PierceResidues.Paper.Window.general_run

-- PiercePointRun
#print axioms PierceResidues.Paper.OrderScale.three_cost
#print axioms PierceResidues.Paper.Window.point_three
#print axioms PierceResidues.Paper.Window.point_run
#print axioms PierceResidues.Paper.Window.restart_run

-- PierceBundle
#print axioms PierceResidues.Paper.landed_val
#print axioms PierceResidues.Paper.landed_den
#print axioms PierceResidues.Paper.landed_union
#print axioms PierceResidues.Paper.landed_empty
#print axioms PierceResidues.Paper.landed_start
#print axioms PierceResidues.Paper.pin_decomp
#print axioms PierceResidues.Paper.pin_smul
#print axioms PierceResidues.Paper.pin_sub
#print axioms PierceResidues.Paper.volume_pin
#print axioms PierceResidues.Paper.volume_sum
#print axioms PierceResidues.Paper.volume_smul
#print axioms PierceResidues.Paper.ship_pin
#print axioms PierceResidues.Paper.ship_join

-- PierceGates
#print axioms PierceResidues.Paper.caps_empty
#print axioms PierceResidues.Paper.after_empty
#print axioms PierceResidues.Paper.caps_single
#print axioms PierceResidues.Paper.separate_tests
#print axioms PierceResidues.Paper.before_left
#print axioms PierceResidues.Paper.before_right
#print axioms PierceResidues.Paper.caps_union
#print axioms PierceResidues.Paper.ship_congr
#print axioms PierceResidues.Paper.ship_empty
#print axioms PierceResidues.Paper.ship_ordered

-- PiercePaint
#print axioms PierceResidues.Paper.weight_one
#print axioms PierceResidues.Paper.colour_empty
#print axioms PierceResidues.Paper.colour_one
#print axioms PierceResidues.Paper.colour_abs
#print axioms PierceResidues.Paper.colour_joint
#print axioms PierceResidues.Paper.batch_formula
#print axioms PierceResidues.Paper.batch_joint
#print axioms PierceResidues.Paper.batch_congr
#print axioms PierceResidues.Paper.ship_false
#print axioms PierceResidues.Paper.batch_filter

-- PierceSparse
#print axioms PierceResidues.Paper.Window.use_sub
#print axioms PierceResidues.Paper.Window.use_mono
#print axioms PierceResidues.Paper.Window.use_before
#print axioms PierceResidues.Paper.Window.sparse_words
#print axioms PierceResidues.Paper.Window.list_iff
#print axioms PierceResidues.Paper.Window.list_zero
#print axioms PierceResidues.Paper.Window.list_cons
#print axioms PierceResidues.Paper.Window.list_last

-- PierceLastWord
#print axioms PierceResidues.Paper.last_inj
#print axioms PierceResidues.Paper.Window.list_sum
#print axioms PierceResidues.Paper.Window.word_split
#print axioms PierceResidues.Paper.Window.chosen_sum
#print axioms PierceResidues.Paper.Window.batch_step

-- PierceExactRun
#print axioms PierceResidues.Paper.restrict_all
#print axioms PierceResidues.Paper.single_ship
#print axioms PierceResidues.Paper.Window.advance_value
#print axioms PierceResidues.Paper.Window.frame_value
#print axioms PierceResidues.Paper.Window.frame_end
#print axioms PierceResidues.Paper.Window.batch_size

-- PiercePositive
#print axioms PierceResidues.Paper.synthesis_mono
#print axioms PierceResidues.Paper.ship_initial
#print axioms PierceResidues.Paper.batch_initial
#print axioms PierceResidues.Paper.batch_component
#print axioms PierceResidues.Paper.positive_colour
#print axioms PierceResidues.Paper.batch_mono

-- PierceCenter
#print axioms PierceResidues.Paper.centered_eq
#print axioms PierceResidues.Paper.center_nomass
#print axioms PierceResidues.Paper.uniform_range
#print axioms PierceResidues.Paper.Supports.centered
#print axioms PierceResidues.Paper.center_bound
#print axioms PierceResidues.Paper.center_volume
#print axioms PierceResidues.Paper.uniform_single
#print axioms PierceResidues.Paper.initial_range
#print axioms PierceResidues.Paper.initial_support
#print axioms PierceResidues.Paper.capRow.center
#print axioms PierceResidues.Paper.cap_wave

-- PierceSeed
#print axioms PierceResidues.Paper.loads_pos
#print axioms PierceResidues.Paper.loads_sum
#print axioms PierceResidues.Paper.batch_cap
#print axioms PierceResidues.Paper.batch_reset
#print axioms PierceResidues.Paper.batch_support
#print axioms PierceResidues.Paper.batch_start

-- PierceJoined
#print axioms PierceResidues.Paper.Window.across
#print axioms PierceResidues.Paper.Window.joined_tint
#print axioms PierceResidues.Paper.Window.joined_left
#print axioms PierceResidues.Paper.Window.joined_right
#print axioms PierceResidues.Paper.Window.joined_sparse

-- PierceJointCost
#print axioms PierceResidues.Paper.split_word
#print axioms PierceResidues.Paper.Window.chosen_prod
#print axioms PierceResidues.Paper.Window.joined_test
#print axioms PierceResidues.Paper.Window.joined_row

-- PierceBegin
#print axioms PierceResidues.Paper.pow_inside
#print axioms PierceResidues.Paper.pow_positive
#print axioms PierceResidues.Paper.Window.origin_cost
#print axioms PierceResidues.Paper.Window.start_estimate
#print axioms PierceResidues.Paper.Window.reset_cost
#print axioms PierceResidues.Paper.Window.first_stages
#print axioms PierceResidues.Paper.Window.short_restart

-- PierceRestart
#print axioms PierceResidues.Paper.Window.centered_run
#print axioms PierceResidues.Paper.Window.centered_batch
#print axioms PierceResidues.Paper.Window.general_batch

-- PierceDifference
#print axioms PierceResidues.Paper.centered_sum
#print axioms PierceResidues.Paper.centered_smul
#print axioms PierceResidues.Paper.centered_pin
#print axioms PierceResidues.Paper.centered_words
#print axioms PierceResidues.Paper.batch_centered
#print axioms PierceResidues.Paper.difference_volume
#print axioms PierceResidues.Paper.centered_identity

-- PierceTotals
#print axioms PierceResidues.Paper.both_counts
#print axioms PierceResidues.Paper.post_interval
#print axioms PierceResidues.Paper.pre_from_hist
#print axioms PierceResidues.Paper.hist_lengths
#print axioms PierceResidues.Paper.counts_joint
#print axioms PierceResidues.Paper.length_filter

-- PierceJunction
#print axioms PierceResidues.Paper.shade_le
#print axioms PierceResidues.Paper.GroupEstimate.extract
#print axioms PierceResidues.Paper.GroupEstimate.bound
#print axioms PierceResidues.Paper.rejected_eq

-- PierceFinishPair
#print axioms PierceResidues.Paper.combine_loss
#print axioms PierceResidues.Paper.finish_pair
#print axioms PierceResidues.Paper.allowed_product
#print axioms PierceResidues.Paper.decay_geometric
#print axioms PierceResidues.Paper.space_pos
#print axioms PierceResidues.Paper.space_bound
#print axioms PierceResidues.Paper.countsOK.count

-- PierceTiling
#print axioms PierceResidues.Paper.Tiling.tint
#print axioms PierceResidues.Paper.Tiling.sub
#print axioms PierceResidues.Paper.Tiling.away
#print axioms PierceResidues.Paper.Tiling.apart
#print axioms PierceResidues.Paper.Tiling.sum_bins

-- PierceMesh
#print axioms PierceResidues.Paper.Scale.mesh_lower
#print axioms PierceResidues.Paper.Scale.mesh_upper
#print axioms PierceResidues.Paper.bin_lower
#print axioms PierceResidues.Paper.bin_upper
#print axioms PierceResidues.Paper.make_slot
#print axioms PierceResidues.Paper.cut_exists

-- PierceTileCells
#print axioms PierceResidues.Paper.tile_in_cell
#print axioms PierceResidues.Paper.tile_remainder
#print axioms PierceResidues.Paper.tile_cell
#print axioms PierceResidues.Paper.tile_cells

-- PierceClean
#print axioms PierceResidues.Paper.Tiling.good_regular
#print axioms PierceResidues.Paper.Tiling.in_use
#print axioms PierceResidues.Paper.Tiling.good_sparse
#print axioms PierceResidues.Paper.Tiling.clean_choice
#print axioms PierceResidues.Paper.Tiling.clean_batch
#print axioms PierceResidues.Paper.Tiling.clean_general

-- PierceBadDigits
#print axioms PierceResidues.Paper.nu_pos
#print axioms PierceResidues.Paper.bin_eventually
#print axioms PierceResidues.Paper.ordinary_empty
#print axioms PierceResidues.Paper.ordinary_single
#print axioms PierceResidues.Paper.ordinary_rare
#print axioms PierceResidues.Paper.Tiling.total_bad

-- PierceMulti
#print axioms PierceResidues.Paper.Slot.multi_point
#print axioms PierceResidues.Paper.Slot.multi_price
#print axioms PierceResidues.Paper.Slot.single_price
#print axioms PierceResidues.Paper.Slot.rare_bound

-- PierceRare
#print axioms PierceResidues.Paper.BinScale.reserve
#print axioms PierceResidues.Paper.BinScale.add
#print axioms PierceResidues.Paper.Tiling.mass_sum
#print axioms PierceResidues.Paper.Tiling.tilted_narrow
#print axioms PierceResidues.Paper.Tiling.total_rare

-- PierceCleanLoss
#print axioms PierceResidues.Paper.prob_inside
#print axioms PierceResidues.Paper.prob_any
#print axioms PierceResidues.Paper.Tiling.dirty
#print axioms PierceResidues.Paper.Tiling.clean_loss

-- PierceLater
#print axioms PierceResidues.Paper.clean_groups
#print axioms PierceResidues.Paper.localRate_pos
#print axioms PierceResidues.Paper.localRate_le
#print axioms PierceResidues.Paper.later_pair

-- PierceLaterEst
#print axioms PierceResidues.Paper.scale_floor
#print axioms PierceResidues.Paper.later_est
#print axioms PierceResidues.Paper.local_of_initial
#print axioms PierceResidues.Paper.comparison_of_initial
#print axioms PierceResidues.Paper.main_of_initial

-- PierceBinCut
#print axioms PierceResidues.Paper.Tiling.left_end
#print axioms PierceResidues.Paper.Tiling.endpoint_eq
#print axioms PierceResidues.Paper.Tiling.bins_ext
#print axioms PierceResidues.Paper.Tiling.bisect

-- PierceScore
#print axioms PierceResidues.Paper.word_parts
#print axioms PierceResidues.Paper.Tiling.first_split
#print axioms PierceResidues.Paper.Tiling.bins_induction
#print axioms PierceResidues.Paper.Tiling.charge_left
#print axioms PierceResidues.Paper.Tiling.charge_right
#print axioms PierceResidues.Paper.Tiling.score_single
#print axioms PierceResidues.Paper.Tiling.score_joint

-- PierceOrdinary
#print axioms PierceResidues.Paper.Tiling.clean_joint
#print axioms PierceResidues.Paper.Tiling.clean_single
#print axioms PierceResidues.Paper.Tiling.score_info
#print axioms PierceResidues.Paper.Tiling.clean_iff

-- PierceTolls
#print axioms PierceResidues.Paper.join_value
#print axioms PierceResidues.Paper.expense_joint
#print axioms PierceResidues.Paper.expense_tail
#print axioms PierceResidues.Paper.Tiling.toll_pos
#print axioms PierceResidues.Paper.Tiling.toll_joint
#print axioms PierceResidues.Paper.Tiling.toll_single
#print axioms PierceResidues.Paper.Tiling.toll_expense

-- PierceCargo
#print axioms PierceResidues.Paper.Carried.up
#print axioms PierceResidues.Paper.Carried.delivery
#print axioms PierceResidues.Paper.Carried.group
#print axioms PierceResidues.Paper.Carried.price
#print axioms PierceResidues.Paper.Carried.quoted

-- PiercePartition
#print axioms PierceResidues.Paper.UniquePart.sum
#print axioms PierceResidues.Paper.UniquePart.bound
#print axioms PierceResidues.Paper.piece_mem
#print axioms PierceResidues.Paper.piece_joint
#print axioms PierceResidues.Paper.piece_first
#print axioms PierceResidues.Paper.piece_last
#print axioms PierceResidues.Paper.batch_empty_gate
#print axioms PierceResidues.Paper.volume_zero

-- PierceEarliest
#print axioms PierceResidues.Paper.Tiling.firstBad_unique
#print axioms PierceResidues.Paper.Tiling.firstBad_exists
#print axioms PierceResidues.Paper.Tiling.mark_unique
#print axioms PierceResidues.Paper.Tiling.charge_here
#print axioms PierceResidues.Paper.Tiling.firstBad_iff
#print axioms PierceResidues.Paper.Tiling.score_split

-- PierceCutCounts
#print axioms PierceResidues.Paper.ways_iff
#print axioms PierceResidues.Paper.ways_card
#print axioms PierceResidues.Paper.Tiling.mark_iff
#print axioms PierceResidues.Paper.Tiling.breakdown_iff
#print axioms PierceResidues.Paper.Tiling.breakdown_unique
#print axioms PierceResidues.Paper.Tiling.three_batches

-- PierceSaving
#print axioms PierceResidues.Paper.Scale.polynomial
#print axioms PierceResidues.Paper.Scale.allowance
#print axioms PierceResidues.Paper.Scale.count_choices
#print axioms PierceResidues.Paper.runPrice_pos
#print axioms PierceResidues.Paper.Scale.save
#print axioms PierceResidues.Paper.Tiling.sum_ways

-- PierceOneRange
#print axioms PierceResidues.Paper.Tiling.clean_bound
#print axioms PierceResidues.Paper.Tiling.control_piece
#print axioms PierceResidues.Paper.Tiling.control

-- PierceTauMean
#print axioms PierceResidues.Paper.tau_sum_start
#print axioms PierceResidues.Paper.baseFee_large
#print axioms PierceResidues.Paper.bottom_weight
#print axioms PierceResidues.Paper.bottom_expense

-- PierceSeedCost
#print axioms PierceResidues.Paper.seed_limit
#print axioms PierceResidues.Paper.seed_price

-- PierceExtendCost
#print axioms PierceResidues.Paper.Tiling.cost_unique
#print axioms PierceResidues.Paper.seed_controlled
#print axioms PierceResidues.Paper.controlled_support
#print axioms PierceResidues.Paper.Controlled.piece
#print axioms PierceResidues.Paper.Controlled.extend

-- PierceHead
#print axioms PierceResidues.Paper.head_eventually
#print axioms PierceResidues.Paper.poly_power
#print axioms PierceResidues.Paper.Head.counts
#print axioms PierceResidues.Paper.Head.conductors
#print axioms PierceResidues.Paper.Head.floor_cost
#print axioms PierceResidues.Paper.Head.next

-- PierceMultiscale
#print axioms PierceResidues.Paper.Head.start
#print axioms PierceResidues.Paper.Head.extend
#print axioms PierceResidues.Paper.Head.full_prefix
#print axioms PierceResidues.Paper.Head.prefix_tail

-- PierceFirstGroup
#print axioms PierceResidues.Paper.Head.whole
#print axioms PierceResidues.Paper.Head.two
#print axioms PierceResidues.Paper.Head.groups
#print axioms PierceResidues.Paper.Head.losses

-- PierceFirst
#print axioms PierceResidues.Paper.Head.first_pair
#print axioms PierceResidues.Paper.first_est
#print axioms PierceResidues.Paper.initial_estimate

-- PierceTheorems
#print axioms PierceResidues.Paper.comparison
#print axioms PierceResidues.Paper.main
#print axioms PierceResidues.Paper.uniform_mean
#print axioms PierceResidues.Paper.coprime_mean

-- PierceTransport
#print axioms PierceResidues.Paper.Distribution.complete
#print axioms PierceResidues.Paper.Coupling.mono
#print axioms PierceResidues.Paper.Coupling.union
#print axioms PierceResidues.Paper.Coupling.right_event

-- PierceMatch
#print axioms PierceResidues.Paper.Distribution.within
#print axioms PierceResidues.Paper.fibres
#print axioms PierceResidues.Paper.Distribution.strict_couple

-- PierceGridCoupling
#print axioms PierceResidues.Paper.match_grid
#print axioms PierceResidues.Paper.tally_grid
#print axioms PierceResidues.Paper.before_sum
#print axioms PierceResidues.Paper.tally_bounds
#print axioms PierceResidues.Paper.same_histogram

-- PierceCellTail
#print axioms PierceResidues.Paper.hist_piece
#print axioms PierceResidues.Paper.hist_mean
#print axioms PierceResidues.Paper.hist_chernoff
#print axioms PierceResidues.Paper.hist_upper
#print axioms PierceResidues.Paper.overflow_bound

-- PierceSimultaneous
#print axioms PierceResidues.Paper.GridCoupling.simultaneous
#print axioms PierceResidues.Paper.simultaneous_width
#print axioms PierceResidues.Paper.small_width
#print axioms PierceResidues.Paper.simultaneous

-- PierceCharacteristic
#print axioms PierceResidues.Paper.cisReal_norm
#print axioms PierceResidues.Paper.GridCoupling.char_bound
#print axioms PierceResidues.Paper.complex_generating
#print axioms PierceResidues.Paper.sampleCount_expand
#print axioms PierceResidues.Paper.model_formula

-- PierceBernoulli
#print axioms PierceResidues.Paper.contract_product
#print axioms PierceResidues.Paper.change_size
#print axioms PierceResidues.Paper.cis_small
#print axioms PierceResidues.Paper.change_contract
#print axioms PierceResidues.Paper.change_exp_contract
#print axioms PierceResidues.Paper.change_error
#print axioms PierceResidues.Paper.poisson_bound

-- PierceGaussianExponent
#print axioms PierceResidues.Paper.cubic_error
#print axioms PierceResidues.Paper.gaussian_scale
#print axioms PierceResidues.Paper.angle_cubic
#print axioms PierceResidues.Paper.exponent_error

-- PierceCharLimit
#print axioms PierceResidues.Paper.angle_limit
#print axioms PierceResidues.Paper.small_angle
#print axioms PierceResidues.Paper.exponent_limit
#print axioms PierceResidues.Paper.char_close
#print axioms PierceResidues.Paper.independent_limit
#print axioms PierceResidues.Paper.cutoff_ratio
#print axioms PierceResidues.Paper.grid_limit

-- PierceNormal
#print axioms PierceResidues.Paper.empirical_probability
#print axioms PierceResidues.Paper.countDistribution_eq
#print axioms PierceResidues.Paper.empirical_char
#print axioms PierceResidues.Paper.normal_limit

-- PierceTailScales
#print axioms PierceResidues.Paper.short_equiv
#print axioms PierceResidues.Paper.tail_real
#print axioms PierceResidues.Paper.root_tail
#print axioms PierceResidues.Paper.log_power_tail

-- PierceDisjoint
#print axioms PierceResidues.Paper.upper_product
#print axioms PierceResidues.Paper.upper_digits_loss
#print axioms PierceResidues.Paper.tiny_word
#print axioms PierceResidues.Paper.sparse_words

-- PierceWordEscape
#print axioms PierceResidues.Paper.sparse_grid_words
#print axioms PierceResidues.Paper.support_scale
#print axioms PierceResidues.Paper.word_escape
#print axioms PierceResidues.Paper.gridSupport_limit

-- PierceOverlap
#print axioms PierceResidues.Paper.word_modulus
#print axioms PierceResidues.Paper.common_word_inner

-- PierceExpansion
#print axioms PierceResidues.Paper.full_trace
#print axioms PierceResidues.Paper.series_cons
#print axioms PierceResidues.Paper.reconstruct
#print axioms PierceResidues.Paper.pierce_expansion

-- PierceRealTrace
#print axioms PierceResidues.Paper.RealTrace.inverse
#print axioms PierceResidues.Paper.inverseReal_trace
#print axioms PierceResidues.Paper.RealTrace.unique

-- PierceRealLaw
#print axioms PierceResidues.Paper.cylinder_interval
#print axioms PierceResidues.Paper.real_law
#print axioms PierceResidues.Paper.cylinder_union

-- PierceMertens
#print axioms PierceResidues.Paper.prime_log_sum
#print axioms PierceResidues.Paper.geom_sharp
#print axioms PierceResidues.Paper.harmonic_exp
#print axioms PierceResidues.Paper.mertens
#print axioms PierceResidues.Paper.prime_harmonic_divisors

-- PierceLocalSeries
#print axioms PierceResidues.Paper.higher_summable
#print axioms PierceResidues.Paper.higher_nonneg
#print axioms PierceResidues.Paper.series_higher
#print axioms PierceResidues.Paper.series_bound
#print axioms PierceResidues.Paper.primeCost_sum

-- PiercePolynomial
#print axioms PierceResidues.Paper.split_multiplicative
#print axioms PierceResidues.Paper.mean_euler
#print axioms PierceResidues.Paper.mean_polynomial
#print axioms PierceResidues.Paper.squaredWeight_mult
#print axioms PierceResidues.Paper.multiplicative_moment

-- PierceDivisorPowers
#print axioms PierceResidues.Paper.tauWeight_val
#print axioms PierceResidues.Paper.tauWeight_mult
#print axioms PierceResidues.Paper.divisor_power_mean
#print axioms PierceResidues.Paper.small_prime_charge
#print axioms PierceResidues.Paper.divisor_maximum

-- PierceUniformScale
#print axioms PierceResidues.Paper.order_fixed
#print axioms PierceResidues.Paper.order_uniform
#print axioms PierceResidues.Paper.cap_positive
#print axioms PierceResidues.Paper.cap_log
#print axioms PierceResidues.Paper.cap_room
#print axioms PierceResidues.Paper.poly_real

-- PierceProposition
#print axioms PierceResidues.Paper.Window.tint_both
#print axioms PierceResidues.Paper.Window.after_preceding
#print axioms PierceResidues.Paper.ordered_estimates

-- PierceRationalPhase
#print axioms PierceResidues.Paper.rational_clear
#print axioms PierceResidues.Paper.rational_stable
#print axioms PierceResidues.Paper.rational_energy_le
#print axioms PierceResidues.Paper.rational_projection

-- PierceBinOperators
#print axioms PierceResidues.Paper.Blocks.selected
#print axioms PierceResidues.Paper.Blocks.select_le
#print axioms PierceResidues.Paper.Blocks.fits
#print axioms PierceResidues.Paper.Window.average_row
#print axioms PierceResidues.Paper.Window.average_bound
#print axioms PierceResidues.Paper.Window.average_parts
#print axioms PierceResidues.Paper.Window.average_energy

-- PierceOrderedBins
#print axioms PierceResidues.Paper.Blend.slices
#print axioms PierceResidues.Paper.Window.average_projection
#print axioms PierceResidues.Paper.Window.leading_bin
#print axioms PierceResidues.Paper.Window.following_bin
#print axioms PierceResidues.Paper.Window.average_prior
#print axioms PierceResidues.Paper.Window.average_high
#print axioms PierceResidues.Paper.small_gcd_cancellation

-- PierceDistinctBins
#print axioms PierceResidues.Paper.Window.lastRow_sum
#print axioms PierceResidues.Paper.distinct_last_digits

-- PierceObservable
#print axioms PierceResidues.Paper.full_nonempty
#print axioms PierceResidues.Paper.below_cutoff
#print axioms PierceResidues.Paper.lastDigit_iff
#print axioms PierceResidues.Paper.independent_mass
#print axioms PierceResidues.Paper.real_independent

-- PierceAtomLaws
#print axioms PierceResidues.Paper.atomDistance_iff
#print axioms PierceResidues.Paper.digitRecord_eq
#print axioms PierceResidues.Paper.observed_eq
#print axioms PierceResidues.Paper.observed_grid
#print axioms PierceResidues.Paper.independent_model
#print axioms PierceResidues.Paper.gridDistance_iff
#print axioms PierceResidues.Paper.jointDistance_iff

-- PierceWeightedAtoms
#print axioms PierceResidues.Paper.align_le
#print axioms PierceResidues.Paper.align_mul
#print axioms PierceResidues.Paper.weightedAtom_eq
#print axioms PierceResidues.Paper.weightedAt.sum_bound
#print axioms PierceResidues.Paper.discrepancy_real_part
#print axioms PierceResidues.Paper.small_weighted

-- PierceWeightedComparison
#print axioms PierceResidues.Paper.direct_subgrid
#print axioms PierceResidues.Paper.weighted_comparison

-- PierceNormalization
#print axioms PierceResidues.Paper.sieveMean_trivial
#print axioms PierceResidues.Paper.symbol_trivial

-- PierceSelections
#print axioms PierceResidues.Paper.independent_sum
#print axioms PierceResidues.Paper.selection_probability
#print axioms PierceResidues.Paper.digit_probability
#print axioms PierceResidues.Paper.mean_count
#print axioms PierceResidues.Paper.real_selection

-- PierceFixedTilt
#print axioms PierceResidues.Paper.tilt_fixed

-- PierceMeanMargin
#print axioms PierceResidues.Paper.tail_margin
#print axioms PierceResidues.Paper.mean_margin

-- PierceSharpLayer
#print axioms PierceResidues.Paper.profileSize_nonneg
#print axioms PierceResidues.Paper.profileSize_bound
#print axioms PierceResidues.Paper.harmonic_uniform
#print axioms PierceResidues.Paper.envelope.sharp_norm
#print axioms PierceResidues.Paper.Layer.sharp_norm
#print axioms PierceResidues.Paper.coordinateMax_nonneg
#print axioms PierceResidues.Paper.coordinateMax_cap
#print axioms PierceResidues.Paper.coordinateMax_le
#print axioms PierceResidues.Paper.entrySize_pos
#print axioms PierceResidues.Paper.entrySize_mono

-- PierceSharpExit
#print axioms PierceResidues.Paper.leaveCost_pos
#print axioms PierceResidues.Paper.leaveCost_bound
#print axioms PierceResidues.Paper.Window.split_low
#print axioms PierceResidues.Paper.Window.leave_low

-- PierceSharpCost
#print axioms PierceResidues.Paper.lowCost_pos
#print axioms PierceResidues.Paper.lowCost_bound
#print axioms PierceResidues.Paper.OrderScale.absorb_low
#print axioms PierceResidues.Paper.Window.leaveBound_mono
#print axioms PierceResidues.Paper.Window.leaveBound_cost
#print axioms PierceResidues.Paper.Window.remove_sharp

-- PierceSharpRecurrence
#print axioms PierceResidues.Paper.Window.sizeAt_zero
#print axioms PierceResidues.Paper.Window.gap_sharp
#print axioms PierceResidues.Paper.Window.fee_sharp
#print axioms PierceResidues.Paper.Window.one_step

-- PierceWholeEnding
#print axioms PierceResidues.Paper.Window.whole_ending
#print axioms PierceResidues.Paper.Window.cost_zero
#print axioms PierceResidues.Paper.Window.endingCost

-- PierceSharpIteration
#print axioms PierceResidues.Paper.Start.entry
#print axioms PierceResidues.Paper.Start.absorb
#print axioms PierceResidues.Paper.leading_pos
#print axioms PierceResidues.Paper.leading_bound
#print axioms PierceResidues.Paper.leading_initial
#print axioms PierceResidues.Paper.Window.ending_bound
#print axioms PierceResidues.Paper.Window.ending_pos
#print axioms PierceResidues.Paper.Window.sharp_price
#print axioms PierceResidues.Paper.Window.sharp_iteration

-- PierceSharpPowers
#print axioms PierceResidues.Paper.Window.sharp_order
#print axioms PierceResidues.Paper.Window.sharp_point
#print axioms PierceResidues.Paper.Window.sharp_restart

-- PierceSharpOrdered
#print axioms PierceResidues.Paper.sharp_powers
#print axioms PierceResidues.Paper.ordered_powers

-- PierceSignedPull
#print axioms PierceResidues.Paper.unitProjection_eq
#print axioms PierceResidues.Paper.integer_reduce
#print axioms PierceResidues.Paper.signed_unit_pull

-- PierceDigitEnergy
#print axioms PierceResidues.Paper.pack_eq
#print axioms PierceResidues.Paper.pack_supported
#print axioms PierceResidues.Paper.pack_energy
#print axioms PierceResidues.Paper.unrestricted_row
#print axioms PierceResidues.Paper.kick_total

-- PierceRowFamily
#print axioms PierceResidues.Paper.family_cost
#print axioms PierceResidues.Paper.kick_family
#print axioms PierceResidues.Paper.Window.strike_bound
#print axioms PierceResidues.Paper.Window.strike_family

-- PierceLastEnergy
#print axioms PierceResidues.Paper.Window.last_squares
#print axioms PierceResidues.Paper.Window.last_split
#print axioms PierceResidues.Paper.Window.split_squares
#print axioms PierceResidues.Paper.Window.projected_squares_one
#print axioms PierceResidues.Paper.Window.projected_squares

-- PierceDiagonalSum
#print axioms PierceResidues.Paper.Window.sameDigit_eq
#print axioms PierceResidues.Paper.Window.diagonal_sum
#print axioms PierceResidues.Paper.Window.diagonal_bound
#print axioms PierceResidues.Paper.Window.two_plus

-- PierceLocalRates
#print axioms PierceResidues.Paper.Head.first_norm
#print axioms PierceResidues.Paper.comparison_norms

-- PierceGridAtom
#print axioms PierceResidues.Paper.atom_off_record
#print axioms PierceResidues.Paper.atom_point
#print axioms PierceResidues.Paper.sampling_identity

-- PierceResults
#print axioms PierceResidues.Paper.termination_frequency
#print axioms PierceResidues.Paper.comparison_explicit
#print axioms PierceResidues.Paper.mean_and_tail
