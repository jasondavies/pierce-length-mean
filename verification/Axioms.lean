module

import PierceResidues
import PierceGrid
import PierceSampling
import PierceEnding
import PierceDigits
import PierceLow
import PierceInitial
import PierceTransfer
import PierceLifts
import PierceFourier
import PierceProjection
import PierceSpectrum
import PierceOrdered
import PierceRefined
import PierceWords
import PierceIndependent
import PierceShort
import PierceStatements
import PierceMean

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
