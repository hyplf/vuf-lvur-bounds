import VUFBounds.Channels
import VUFBounds.Engineering
import VUFBounds.Extrema
import VUFBounds.Limits
import VUFBounds.Operating
import VUFBounds.Readings
import VUFBounds.Triangle

-- VUFBounds/Angles.lean
#print axioms VUFBounds.ap_sides
#print axioms VUFBounds.sector_min_angle
#print axioms VUFBounds.min_angle_attained
#print axioms VUFBounds.lower_equality_angles
#print axioms VUFBounds.reduced_top_equality
#print axioms VUFBounds.sector_max_angle
#print axioms VUFBounds.upper_equality_angles

-- VUFBounds/Certificates.lean
#print axioms VUFBounds.inverse_stable_min
#print axioms VUFBounds.inverse_stable_max
#print axioms VUFBounds.lower_certificate
#print axioms VUFBounds.upper_certificate
#print axioms VUFBounds.lower_strictMono
#print axioms VUFBounds.uPlus_lower
#print axioms VUFBounds.uPlus_over_L_strictMono
#print axioms VUFBounds.lower_gain_decreases

-- VUFBounds/Channels.lean
#print axioms VUFBounds.dft_line_interval

-- VUFBounds/Composition.lean
#print axioms VUFBounds.phase_interval
#print axioms VUFBounds.composed_interval

-- VUFBounds/Engineering.lean
#print axioms VUFBounds.corollary1_compliance
#print axioms VUFBounds.corollary1_ambiguity
#print axioms VUFBounds.rounded_readings
#print axioms VUFBounds.rounded_readings_half_open
#print axioms VUFBounds.corollary2_rms
#print axioms VUFBounds.corollary2_rms_upper_attained
#print axioms VUFBounds.nema_five_percent
#print axioms VUFBounds.compliance_95_percent
#print axioms VUFBounds.pooling_rms_certificate
#print axioms VUFBounds.pooling_chord_certificate
#print axioms VUFBounds.pooling_direct_D_counterexample

-- VUFBounds/Envelope.lean
#print axioms VUFBounds.lower_root
#print axioms VUFBounds.lower_lt_half
#print axioms VUFBounds.sector_lower_equality
#print axioms VUFBounds.lower_bound
#print axioms VUFBounds.lower_attained_sector
#print axioms VUFBounds.forward_interval

-- VUFBounds/Extrema.lean
#print axioms VUFBounds.lower_iff_progression
#print axioms VUFBounds.reduced_strictAnti
#print axioms VUFBounds.negative_family
#print axioms VUFBounds.negative_family_range
#print axioms VUFBounds.ordered_max_shape
#print axioms VUFBounds.ordered_min_shape

-- VUFBounds/Inverse.lean
#print axioms VUFBounds.upper_mem
#print axioms VUFBounds.highH_spec
#print axioms VUFBounds.lowH_spec
#print axioms VUFBounds.fromH_spec
#print axioms VUFBounds.inverse_order
#print axioms VUFBounds.inverse_closed
#print axioms VUFBounds.inverse_half_open
#print axioms VUFBounds.inverse_endpoints
#print axioms VUFBounds.balance_iff
#print axioms VUFBounds.reading_lt_one
#print axioms VUFBounds.half_open_sharp

-- VUFBounds/Limits.lean
#print axioms VUFBounds.lower_gain_at_balance
#print axioms VUFBounds.lower_gain_at_one
#print axioms VUFBounds.min_angle_at_balance

-- VUFBounds/Measured.lean
#print axioms VUFBounds.cis_norm
#print axioms VUFBounds.inverse_channels
#print axioms VUFBounds.inverse_rotation
#print axioms VUFBounds.rotation_range
#print axioms VUFBounds.measured_true_interval

-- VUFBounds/Multiplier.lean
#print axioms VUFBounds.gain_parameter
#print axioms VUFBounds.gain_at_star
#print axioms VUFBounds.exact_universal_multiplier
#print axioms VUFBounds.universal_multiplier_attained

-- VUFBounds/Operating.lean
#print axioms VUFBounds.kGain_derivative
#print axioms VUFBounds.kGain_increasing
#print axioms VUFBounds.kGain_decreasing
#print axioms VUFBounds.kOf_increasing
#print axioms VUFBounds.operating_gain_increases
#print axioms VUFBounds.five_percent_band
#print axioms VUFBounds.k_parameter_interval
#print axioms VUFBounds.k_parameter_onto
#print axioms VUFBounds.optimum_decimals

-- VUFBounds/Phasors.lean
#print axioms VUFBounds.zero_sequence_free
#print axioms VUFBounds.negSeq_norm
#print axioms VUFBounds.phasor_magnitudes
#print axioms VUFBounds.lineLVUR_eq
#print axioms VUFBounds.exists_LVUR_gt_VUF
#print axioms VUFBounds.exists_VUF_gt_two_div_sqrt_three_LVUR
#print axioms VUFBounds.omega_relations
#print axioms VUFBounds.cyclic_line_ratio
#print axioms VUFBounds.conjugation_reciprocal

-- VUFBounds/Readings.lean
#print axioms VUFBounds.two_percent_reading
#print axioms VUFBounds.five_percent_reading
#print axioms VUFBounds.ten_percent_reading
#print axioms VUFBounds.twenty_percent_reading
#print axioms VUFBounds.table1_thresholds
#print axioms VUFBounds.two_percent_counterexample

-- VUFBounds/Sector.lean
#print axioms VUFBounds.hRatio_mem
#print axioms VUFBounds.lvur_even
#print axioms VUFBounds.lvur_periodic
#print axioms VUFBounds.sector_representative
#print axioms VUFBounds.lvur_of_representative
#print axioms VUFBounds.sector_order
#print axioms VUFBounds.mid_cos
#print axioms VUFBounds.last_cos
#print axioms VUFBounds.sum_magnitude_sq
#print axioms VUFBounds.continuous_lvur

-- VUFBounds/Shapes.lean
#print axioms VUFBounds.residual_strictMono
#print axioms VUFBounds.reduced_residual
#print axioms VUFBounds.ordered_shape_data
#print axioms VUFBounds.ordered_residual

-- VUFBounds/Triangle.lean
#print axioms VUFBounds.heron_beta
#print axioms VUFBounds.from_magnitudes
#print axioms VUFBounds.triangle_realization
#print axioms VUFBounds.equilateral_case
#print axioms VUFBounds.phasor_area_invariant

-- VUFBounds.lean
#print axioms VUFBounds.reduced_upper
#print axioms VUFBounds.upper_bound
#print axioms VUFBounds.upper_attained
#print axioms VUFBounds.magnitude_pos
#print axioms VUFBounds.magnitude_sq
#print axioms VUFBounds.magnitude_invariant
#print axioms VUFBounds.upper_invariant
#print axioms VUFBounds.topShape_strictAnti
#print axioms VUFBounds.normalized_invariant
