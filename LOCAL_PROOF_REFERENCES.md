# Local manuscript proof references

G-numbers identify source files. Formal component references are not claims that every analytical assembly is formalized.

## prop:semigroup

Formal counterparts: concrete translation composition and associative block product.

- `CollatzFormal/GeneralG01AffineWords.lean`: `CollatzFormal.GeneralG01.translation_append`
- `CollatzFormal/GeneralG96ArithmeticBlockSemigroup.lean`: `CollatzFormal.GeneralG96.compose_assoc`
- `CollatzFormal/GeneralG96ArithmeticBlockSemigroup.lean`: `CollatzFormal.GeneralG96.word_append`

## prop:cylinder

Formal counterparts: exact cylinder class, affine trace and guarded precision; the displayed pullback formula specializes these identities.

- `CollatzFormal/GeneralG12ExactCylinders.lean`: `CollatzFormal.GeneralG12.exact_cylinder`
- `CollatzFormal/GeneralG97ExactIntegerTrace.lean`: `CollatzFormal.GeneralG97.trace_affine`
- `CollatzFormal/GeneralG100GuardedResidueRG.lean`: `CollatzFormal.GeneralG100.guarded_exact`
- `CollatzFormal/GeneralG100GuardedResidueRG.lean`: `CollatzFormal.GeneralG100.precision_consumption`

## lem:inject

Formal counterpart: fixed-length, fixed-total injectivity for positive valuation words.

- `CollatzFormal/GeneralG07TranslationInjective.lean`: `CollatzFormal.GeneralG07.translation_injective_fixed_total`

## prop:zeroth

Analytical proof; the finite Gibbs variational ingredients are related to the scalar entropy inequality.

- `CollatzFormal/GeneralG152FiniteRelativeEntropy.lean`: `CollatzFormal.GeneralG152.scalar_gibbs`

## prop:firstlaw

Formal components: finite energy balance, field work, and Gibbs differentiation; the canonical differential and Maxwell relation are derived above.

- `CollatzFormal/GeneralG145EnergyBalance.lean`: `CollatzFormal.GeneralG145.energy_balance`
- `CollatzFormal/GeneralG145EnergyBalance.lean`: `CollatzFormal.GeneralG145.field_work`
- `CollatzFormal/GeneralG105FiniteGibbsCalculus.lean`: `CollatzFormal.GeneralG105.fluctuation_response`
- `CollatzFormal/GeneralG105FiniteGibbsCalculus.lean`: `CollatzFormal.GeneralG105.log_partition_response`
- `CollatzFormal/GeneralG106Susceptibility.lean`: `CollatzFormal.GeneralG106.susceptibility`

## prop:secondlaw

Formal components: relative entropy nonnegativity and the free-energy identity for strictly positive finite laws. The proof above includes zero weights, Markov contraction and the conditional decomposition.

- `CollatzFormal/GeneralG152FiniteRelativeEntropy.lean`: `CollatzFormal.GeneralG152.relativeEntropy_nonneg`
- `CollatzFormal/GeneralG152FiniteRelativeEntropy.lean`: `CollatzFormal.GeneralG152.free_energy_excess`

## thm:thirdlaw

Formal components: ground-state energy bounds and energy-density estimate. The uniform entropy limit is obtained by the geometric entropy bound above.

- `CollatzFormal/GeneralG145EnergyBalance.lean`: `CollatzFormal.GeneralG145.ground_bound`
- `CollatzFormal/GeneralG145EnergyBalance.lean`: `CollatzFormal.GeneralG145.ground_unique_energy`
- `CollatzFormal/GeneralG154ResolvedFluctuation.lean`: `CollatzFormal.GeneralG154.ground_energy_density`

## lem:gap

Formal counterpart for the gap estimate conditional on a logarithmic lower bound: the hypothesis is supplied analytically by Matveev in the proof above.

- `CollatzFormal/GeneralG67UniformGapLoss.lean`: `CollatzFormal.GeneralG67.gapLoss_subextensive`
- `CollatzFormal/GeneralG80SurvivorGapBudget.lean`: `CollatzFormal.GeneralG80.gap_budget_of_log_bound`

## lem:cyclicD

Formal counterpart: concrete denominator rotation; its proof uses the cancellation invariance.

- `CollatzFormal/GeneralG44ActualGcdBuckets.lean`: `CollatzFormal.GeneralG44.actual_denominator_rotation`

## thm:sector

Formal counterpart: integrated divisor counting with polynomial prefactor $r(r+1)^2(K+1)^2$ and the same exponential rate. The centered proof above yields the displayed prefactor.

- `CollatzFormal/GeneralG42IntegratedDeletion.lean`: `CollatzFormal.GeneralG42.integrated_per_divisor`
- `CollatzFormal/GeneralG43ConcreteDivisorCount.lean`: `CollatzFormal.GeneralG43.actual_per_divisor_polynomial`
- `CollatzFormal/GeneralG44ActualGcdBuckets.lean`: `CollatzFormal.GeneralG44.actual_bucket_bound`
- `CollatzFormal/GeneralG87SurvivorCoexistenceMargin.lean`: `CollatzFormal.GeneralG87.survivor_entropy_deletion_eq`

## thm:pressure

Formal counterpart: survivor pressure limit for $\beta>0$, $t<\beta$, with explicit logarithmic-gap input supplied by Lemma~\ref{lem:gap}; the positive-field theorem has an independent proof.

- `CollatzFormal/GeneralG79SurvivorPressureLimit.lean`: `CollatzFormal.GeneralG79.survivor_pressure_limit`
- `CollatzFormal/GeneralG79SurvivorPressureLimit.lean`: `CollatzFormal.GeneralG79.survivor_positive_pressure_limit`
- `CollatzFormal/GeneralG80SurvivorGapBudget.lean`: `CollatzFormal.GeneralG80.survivor_pressure_limit_of_log_bound`

## thm:balanced

Formal components: intermediate suppression and balanced finite-horizon fields under the gap budget, and uniqueness. The weak limit is assembled in the proof above.

- `CollatzFormal/GeneralG90SurvivorCoexistenceSuppression.lean`: `CollatzFormal.GeneralG90.actual_coexistence_suppression`
- `CollatzFormal/GeneralG94SurvivorMovingCoexistence.lean`: `CollatzFormal.GeneralG94.actual_balanced_coexistence`
- `CollatzFormal/GeneralG95PhaseTilt.lean`: `CollatzFormal.GeneralG95.balanced_unique`

## cor:logistic

Formal components: finite tilt bounds and two-point moments; the weak-convergence argument yields the stated limit.

- `CollatzFormal/GeneralG95PhaseTilt.lean`: `CollatzFormal.GeneralG95.restricted_tilt`
- `CollatzFormal/GeneralG108TwoPhaseScaling.lean`: `CollatzFormal.GeneralG108.weighted_approximation`
- `CollatzFormal/GeneralG108TwoPhaseScaling.lean`: `CollatzFormal.GeneralG108.balanced_two_point_variance`
- `CollatzFormal/GeneralG114CriticalCumulants.lean`: `CollatzFormal.GeneralG114.balanced_tilt_weight`

## prop:kl

Formal components: conditional potential curvature and range bounds. The integrated relative-entropy and total-variation estimates follow analytically above.

- `CollatzFormal/GeneralG110ConditionalPotential.lean`: `CollatzFormal.GeneralG110.cell_potential_curvature`
- `CollatzFormal/GeneralG111MergerError.lean`: `CollatzFormal.GeneralG111.cell_curvature_range`
- `CollatzFormal/GeneralG111MergerError.lean`: `CollatzFormal.GeneralG111.log_potential_increment`

## prop:gibbsness

Analytical proof: explicit stationary circulation and entropy production.


## thm:protocol

Formal components: actual survivor quench, arbitrary-length invariant-weight induction and one-step adjoint algebra. The path likelihood and dissipation identity are assembled above.

- `CollatzFormal/GeneralG146JarzynskiQuench.lean`: `CollatzFormal.GeneralG146.actual_survivor_quench`
- `CollatzFormal/GeneralG153ProtocolInduction.lean`: `CollatzFormal.GeneralG153.full_protocol_partition`
- `CollatzFormal/GeneralG148ReverseKernel.lean`: `CollatzFormal.GeneralG148.adjoint_normalized`
- `CollatzFormal/GeneralG148ReverseKernel.lean`: `CollatzFormal.GeneralG148.crooks_one_step_crossmul`

## prop:dynamicfdt

Formal component: response telescoping. The differentiable stationarity identity and causal response are derived above.

- `CollatzFormal/GeneralG154ResolvedFluctuation.lean`: `CollatzFormal.GeneralG154.response_telescopes`

## thm:hardwork

Formal components: guarded forward and reverse sums and compatibility mass. The logarithmic free-energy decomposition is derived above.

- `CollatzFormal/GeneralG147GuardedWork.lean`: `CollatzFormal.GeneralG147.forward_guarded`
- `CollatzFormal/GeneralG147GuardedWork.lean`: `CollatzFormal.GeneralG147.reverse_guarded`
- `CollatzFormal/GeneralG147GuardedWork.lean`: `CollatzFormal.GeneralG147.compatibility_mass_le_one`

## thm:pair

Formal components: common divisor difference and denominator product bounds with explicit coprimality premises.

- `CollatzFormal/GeneralG116DenominatorProduct.lean`: `CollatzFormal.GeneralG116.common_divisor_difference`
- `CollatzFormal/GeneralG116DenominatorProduct.lean`: `CollatzFormal.GeneralG116.denominator_product`
- `CollatzFormal/GeneralG116DenominatorProduct.lean`: `CollatzFormal.GeneralG116.actual_denominator_product`

## thm:linear

Formal components: affine bucket spacing, linear counting and divisor-fiber aggregation.

- `CollatzFormal/GeneralG120DenominatorFiber.lean`: `CollatzFormal.GeneralG120.affine_bucket_spacing`
- `CollatzFormal/GeneralG121LinearPacking.lean`: `CollatzFormal.GeneralG121.linear_count`
- `CollatzFormal/GeneralG122DivisorAggregation.lean`: `CollatzFormal.GeneralG122.uniform_fiber_bound`

## thm:stop

Formal components: unique reverse fiber, stopping budget and code cardinality; the word-level injection is assembled above.

- `CollatzFormal/GeneralG127StoppingFiber.lean`: `CollatzFormal.GeneralG127.unique_reverse`
- `CollatzFormal/GeneralG127StoppingFiber.lean`: `CollatzFormal.GeneralG127.stop_budget`
- `CollatzFormal/GeneralG129StoppingCount.lean`: `CollatzFormal.GeneralG129.code_card`
- `CollatzFormal/GeneralG129StoppingCount.lean`: `CollatzFormal.GeneralG129.prefix_count`

## thm:escape

Formal components: signed defect divisibility and the nonnegative-initial-value escape specialization. The proof above establishes the absolute-value bound for signed initial values.

- `CollatzFormal/GeneralG103SignedDenominatorEscape.lean`: `CollatzFormal.GeneralG103.signed_defect_divisible`
- `CollatzFormal/GeneralG103SignedDenominatorEscape.lean`: `CollatzFormal.GeneralG103.word_nonreturn_escape`

## thm:div

Formal ingredient: finite nonreturn escape bound; the orbit asymptotics and logarithmic-form estimate give the limit above.

- `CollatzFormal/GeneralG103SignedDenominatorEscape.lean`: `CollatzFormal.GeneralG103.word_nonreturn_escape`

## thm:transport

Formal counterparts: prefix and suffix cancellation transport with explicit coprimality premises.

- `CollatzFormal/GeneralG131CancellationTransport.lean`: `CollatzFormal.GeneralG131.prefix_transport`
- `CollatzFormal/GeneralG131CancellationTransport.lean`: `CollatzFormal.GeneralG131.suffix_transport`
- `CollatzFormal/GeneralG132CancellationRenewal.lean`: `CollatzFormal.GeneralG132.adjacent_unit`

## thm:return

Formal components: affine return equivalence and orbit-clock characterization over a ring with the specified units; the modular specialization is given above.

- `CollatzFormal/GeneralG135ModularAffineReturn.lean`: `CollatzFormal.GeneralG135.affine_return_iff`
- `CollatzFormal/GeneralG136OrbitClock.lean`: `CollatzFormal.GeneralG136.clock_position_iff`
- `CollatzFormal/GeneralG136OrbitClock.lean`: `CollatzFormal.GeneralG136.clock_return_iff`

## \subsection{Composition entropy}

Formal ingredients: survivor rotation and the variational optimizer for the fixed-composition rate.

- `CollatzFormal/GeneralG74SurvivorWords.lean`: `CollatzFormal.GeneralG74.survivor_rotation_exists`
- `CollatzFormal/GeneralG75SurvivorRotation.lean`: `CollatzFormal.GeneralG75.survivor_rotation_partition`
- `CollatzFormal/GeneralG76SurvivorRates.lean`: `CollatzFormal.GeneralG76.survivorFluid_maximizes`

## \subsection{Correlated mixtures rather than a scalar flow}

Formal counterparts: exact guarded composition and precision consumption.

- `CollatzFormal/GeneralG100GuardedResidueRG.lean`: `CollatzFormal.GeneralG100.guarded_exact`
- `CollatzFormal/GeneralG100GuardedResidueRG.lean`: `CollatzFormal.GeneralG100.guarded_assoc`
- `CollatzFormal/GeneralG100GuardedResidueRG.lean`: `CollatzFormal.GeneralG100.precision_consumption`

## \subsection{Stationary current under a coarse projection}

Formal counterparts: pushforward associativity and the concrete same-marginal denominator counterexample.

- `CollatzFormal/GeneralG99CorrelatedBlockRG.lean`: `CollatzFormal.GeneralG99.push_assoc`
- `CollatzFormal/GeneralG99CorrelatedBlockRG.lean`: `CollatzFormal.GeneralG99.denominator_nonclosure`

## \subsection{Switching fixed-point landscape}

Analytical derivation of stationary flux projection, log-sum bound and the sufficient fiber-sum closure condition.


## \section{Effective potentials and hidden arithmetic information}

Formal components: switching cocycle, signed telescoping and expanding-mixture estimates.

- `CollatzFormal/GeneralG101SwitchingWork.lean`: `CollatzFormal.GeneralG101.work_cocycle`
- `CollatzFormal/GeneralG101SwitchingWork.lean`: `CollatzFormal.GeneralG101.signed_telescope`
- `CollatzFormal/GeneralG102FixedPointMixtures.lean`: `CollatzFormal.GeneralG102.expanding_mixture_bounds`

## \begin{proposition}[Quantitative merger error]

Formal counterparts: grouped variance decomposition and conditional potential curvature.

- `CollatzFormal/GeneralG109HiddenFluctuations.lean`: `CollatzFormal.GeneralG109.grouped_variance_decomp`
- `CollatzFormal/GeneralG110ConditionalPotential.lean`: `CollatzFormal.GeneralG110.cell_potential_curvature`

## \begin{corollary}[Logistic crossover]

Formal counterparts: finite Gibbs differentiation and susceptibility.

- `CollatzFormal/GeneralG105FiniteGibbsCalculus.lean`: `CollatzFormal.GeneralG105.fluctuation_response`
- `CollatzFormal/GeneralG105FiniteGibbsCalculus.lean`: `CollatzFormal.GeneralG105.log_partition_response`
- `CollatzFormal/GeneralG106Susceptibility.lean`: `CollatzFormal.GeneralG106.susceptibility`

## \section{Block renormalization and switching work}

Formal components: tangent partition, balanced cumulants and the two-point covariance algebra; the joint limit is derived above.

- `CollatzFormal/GeneralG113TangentResponse.lean`: `CollatzFormal.GeneralG113.actual_tangent_partition`
- `CollatzFormal/GeneralG114CriticalCumulants.lean`: `CollatzFormal.GeneralG114.balanced_cumulants`
- `CollatzFormal/GeneralG114CriticalCumulants.lean`: `CollatzFormal.GeneralG114.two_point_cross_covariance`

## \subsection{Causal response in a stationary process}

Formal components: invariant-weight induction and adjoint flux. The Hatano--Sasa interpretation and housekeeping split follow from the analytical path calculation above.

- `CollatzFormal/GeneralG153ProtocolInduction.lean`: `CollatzFormal.GeneralG153.weightedLaw_eq`
- `CollatzFormal/GeneralG148ReverseKernel.lean`: `CollatzFormal.GeneralG148.adjoint_flow`

## \subsection{Changing horizon and sequential work}

Formal component: finite resolved likelihood ratio; the conditional path entropy calculation is analytical.

- `CollatzFormal/GeneralG154ResolvedFluctuation.lean`: `CollatzFormal.GeneralG154.resolved_ratio`

## \subsection{Critical work fluctuations and phase equilibrium}

Formal components: incremental weight cancellation, two-step growth and final path summation; the full tree identity is derived above.

- `CollatzFormal/GeneralG149GrowthWeights.lean`: `CollatzFormal.GeneralG149.growth_cancel`
- `CollatzFormal/GeneralG149GrowthWeights.lean`: `CollatzFormal.GeneralG149.growth_two_step`
- `CollatzFormal/GeneralG149GrowthWeights.lean`: `CollatzFormal.GeneralG149.final_path_sum`

## \section{Cancellation transport and modular returns}

Formal counterparts: escape-field shift and finite susceptibility; the critical variance limit follows from the joint phase limit.

- `CollatzFormal/GeneralG107ActualEscapeResponse.lean`: `CollatzFormal.GeneralG107.actual_escape_moment_partition`
- `CollatzFormal/GeneralG107ActualEscapeResponse.lean`: `CollatzFormal.GeneralG107.actual_escape_susceptibility`
- `CollatzFormal/GeneralG114CriticalCumulants.lean`: `CollatzFormal.GeneralG114.balanced_escape_coefficient`

## \subsection{Obstruction to a stationary probability on native positive integers}

Formal counterpart: equivalence of finite-cutoff escape and pointwise escape.

- `CollatzFormal/GeneralG98IntegerEscape.lean`: `CollatzFormal.GeneralG98.escape_equiv`

## ensemble:gibbs

Formal counterparts: joint partition and normalized Gibbs law on actual survivor states.

- `CollatzFormal/GeneralG83SurvivorGibbsBridge.lean`: `CollatzFormal.GeneralG83.survivor_joint_partition`
- `CollatzFormal/GeneralG83SurvivorGibbsBridge.lean`: `CollatzFormal.GeneralG83.survivor_joint_pressure`
- `CollatzFormal/GeneralG83SurvivorGibbsBridge.lean`: `CollatzFormal.GeneralG83.gibbs_full`

## prop:elementarysector

Analytical comparison bound from fixed-total numerator injection, cyclic denominator invariance and survivor rotation. R31 adds the named formal components below; integrated analytical counting/limit bridges retain their stated premises.

- `CollatzFormal/GeneralG07TranslationInjective.lean`: `CollatzFormal.GeneralG07.translation_injective_fixed_total`
- `CollatzFormal/GeneralG44ActualGcdBuckets.lean`: `CollatzFormal.GeneralG44.actual_denominator_rotation`
- `CollatzFormal/GeneralG74SurvivorWords.lean`: `CollatzFormal.GeneralG74.survivor_rotation_exists`
- `CollatzFormal/GeneralG155ElementarySector.lean`: `CollatzFormal.GeneralG155.numerator_bound`
- `CollatzFormal/GeneralG155ElementarySector.lean`: `CollatzFormal.GeneralG155.survivor_numerator_bound`
- `CollatzFormal/GeneralG155ElementarySector.lean`: `CollatzFormal.GeneralG155.survivor_bucket_count`
- `CollatzFormal/GeneralG155ElementarySector.lean`: `CollatzFormal.GeneralG155.elementary_excess`

## thm:restrictedpressure

Analytical primitive restriction, repeated-history limit and frozen-pressure criterion; formal ingredients only. R31 adds the named formal components below; integrated analytical counting/limit bridges retain their stated premises.

- `CollatzFormal/GeneralG96ArithmeticBlockSemigroup.lean`: `CollatzFormal.GeneralG96.compose_assoc`
- `CollatzFormal/GeneralG44ActualGcdBuckets.lean`: `CollatzFormal.GeneralG44.actual_bucket_bound`
- `CollatzFormal/GeneralG74SurvivorWords.lean`: `CollatzFormal.GeneralG74.survivor_rotation_exists`
- `CollatzFormal/GeneralG76SurvivorRates.lean`: `CollatzFormal.GeneralG76.survivorFluid_maximizes`
- `CollatzFormal/GeneralG156RestrictedPressure.lean`: `CollatzFormal.GeneralG156.repeat_length_total`
- `CollatzFormal/GeneralG156RestrictedPressure.lean`: `CollatzFormal.GeneralG156.repeated_fixed_point`
- `CollatzFormal/GeneralG156RestrictedPressure.lean`: `CollatzFormal.GeneralG156.retained_count`
- `CollatzFormal/GeneralG156RestrictedPressure.lean`: `CollatzFormal.GeneralG156.half_root_decay`
- `CollatzFormal/GeneralG156RestrictedPressure.lean`: `CollatzFormal.GeneralG156.restricted_fluid_limit`
- `CollatzFormal/GeneralG156RestrictedPressure.lean`: `CollatzFormal.GeneralG156.repeated_rational_fixed_point`

## thm:haartransfer

Analytical finite-interval count, first-failure cutoff and Haar transfer; formal ingredients only. The opposite-sign logarithmic gap specialization uses Matveev analytically. R31 adds the named formal components below; integrated analytical counting/limit bridges retain their stated premises.

- `CollatzFormal/GeneralG12ExactCylinders.lean`: `CollatzFormal.GeneralG12.exact_cylinder`
- `CollatzFormal/GeneralG97ExactIntegerTrace.lean`: `CollatzFormal.GeneralG97.trace_affine`
- `CollatzFormal/GeneralG80SurvivorGapBudget.lean`: `CollatzFormal.GeneralG80.gap_budget_of_log_bound`
- `CollatzFormal/GeneralG157IntervalCylinder.lean`: `CollatzFormal.GeneralG157.odd_index_cylinder`
- `CollatzFormal/GeneralG157IntervalCylinder.lean`: `CollatzFormal.GeneralG157.exact_odd_index_cylinder`
- `CollatzFormal/GeneralG157IntervalCylinder.lean`: `CollatzFormal.GeneralG157.quotient_discrepancy`
- `CollatzFormal/GeneralG158FirstFailure.lean`: `CollatzFormal.GeneralG158.word_add_translation`
- `CollatzFormal/GeneralG158FirstFailure.lean`: `CollatzFormal.GeneralG158.word_den_total`
- `CollatzFormal/GeneralG158FirstFailure.lean`: `CollatzFormal.GeneralG158.first_failure_bound`
- `CollatzFormal/GeneralG158FirstFailure.lean`: `CollatzFormal.GeneralG158.cutoff_budget`
- `CollatzFormal/GeneralG159HaarTransfer.lean`: `CollatzFormal.GeneralG159.weighted_transfer`
- `CollatzFormal/GeneralG159HaarTransfer.lean`: `CollatzFormal.GeneralG159.pressure_error`
- `CollatzFormal/GeneralG159HaarTransfer.lean`: `CollatzFormal.GeneralG159.transferred_pressure_limit`

