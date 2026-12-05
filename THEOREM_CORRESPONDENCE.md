# Paper I — exact source correspondence

The R31 R3 report records a passing scoped audit of 146 modules and 630 named declarations. The publication gate additionally checks the actual pinned dependency checkouts. The paper-specific exact-name index is `DECLARATION_INDEX.csv`. Integrated proofs may use different finite prefactors or explicit hypotheses from printed formulations; an axiom audit does not discharge these premises.

| Printed result | Lean module and declaration (relative to CollatzFormal) | Scope / residual bridge |
|---|---|---|
| Affine composition | G01 `translation_append`; G96 `compose_assoc`, `word_append` | Concrete word composition and abstract semigroup |
| Exact cylinders | G12 `exact_cylinder`; G97 `trace_append`, `trace_affine`; G100 `guarded_exact`, `precision_consumption` | Signed word trace and exact guards; check printed outgoing precision specialization |
| Numerator injectivity | G07 `translation_injective_fixed_total` | Concrete words, fixed total/length, positive valuations |
| Cyclic denominator | G44 `actual_denominator_rotation` | Concrete denominator, positive valuations |
| Finite deletion envelope | G39 `actual_selected_record`; G40 `actual_suffix_cost`; G41 `selected_record_cost`, `parent_slope_prefix_count`; G42 `integrated_per_divisor`; G43 `actual_per_divisor_polynomial`; G44 `actual_bucket_bound`; G87 `survivor_entropy_deletion_eq` | Integrated concrete cardinality chain, larger polynomial prefactor than printed sharp estimate. No Matveev input needed here. |
| Gap loss | G67 `gapLoss_subextensive`; G80 `gap_budget_of_log_bound` | Explicit logarithmic gap input; Matveev not formalized |
| Pressure | G49 `actual_sector_envelope`; G74 `survivor_rotation_exists`; G75 `survivor_rotation_partition`; G76 `survivorFluid_maximizes`; G77 `survivor_upper_eventual`; G79 `survivor_lower_eventual`, `survivor_pressure_limit`, `survivor_positive_pressure_limit` | Actual survivor limit, explicit gap premise in general theorem, domain beta>0 and t<beta; positive version independent of gap input |
| Gibbs measure bridge | G83 `survivor_joint_partition`, `survivor_joint_pressure`, `gibbs_full` | Exact actual survivor state partition |
| Coexistence | G90 `actual_coexistence_suppression`; G94 `actual_balanced_coexistence`; G95 `balanced_unique` | Finite balanced fields and exponential intermediate suppression given gap budget. Weak limit and joint tangent-concentration assembly remain analytical. |
| Static FDT | G105 `fluctuation_response`, `log_partition_response`; G106 `susceptibility`, `variance_nonneg` | Finite Gibbs differentiation; complete first-law and Maxwell derivations in manuscript not individually matched |
| Zeroth/first/third laws | G145 `energy_balance`, `field_work`, `ground_bound`, `ground_unique_energy`; G154 `ground_energy_density` | Finite foundations, additive equilibrium and uniform zero-temperature entropy argument analytical |
| Second law | G152 `relativeEntropy_nonneg`, `free_energy_excess` | Repaired G152 reported PASS in the latest R30 terminal report. Positive finite laws; full conditional KL with zeros and dynamical contraction remain analytical |
| Mixtures and switching | G99 `push_assoc`, `denominator_nonclosure`; G101 `work_cocycle`, `signed_telescope`; G102 `expanding_mixture_bounds` | Exact finite pushforward and counterexample |
| Hidden variance and merger error | G109 `grouped_variance_decomp`; G110 `cell_potential_curvature`; G111 `cell_curvature_range`, `log_potential_increment` | Supporting finite identities; integrated KL/TV estimate analytical |
| Quench and protocols | G146 `jarzynski_quench`, `actual_survivor_quench`; G153 `weightedLaw_eq`, `full_protocol_partition` | Actual quench and recursive weighted protocol induction; path-probability specialization to Crooks not fully formalized |
| Compatibility work and reverse deficit | G147 `forward_guarded`, `reverse_guarded`, `compatibility_mass_le_one`; G148 `adjoint_flow`, `crooks_one_step_crossmul` | Finite support sums and reverse flux; KL and entire path fluctuation theorem require integration |
| Growth work | G149 `growth_cancel`, `growth_two_step`, `final_path_sum` | Finite identities; arbitrary-length growth and dead-end path proof analytical |
| Causal FDT | G154 `response_telescopes` | Telescoping only; stationarity differentiation and long-time response analytical |
| Conditional packing and stopping | G116 `actual_denominator_product`; G120 `affine_bucket_spacing`; G122 `uniform_fiber_bound`; G125 `middle_difference`; G127 `stop_budget`; G129 `code_card`; G133 `two_ended_cut` | Exact supporting bounds and generic code inequalities; printed integrated stopping-code injection and entropy asymptotics analytical |
| Signed escape | G103 `word_nonreturn_escape`; G130 `cancellation_displacement_iff`; G134 `displacement_bound` | Finite signed identities; divergent trajectory asymptotic remains analytical |
| Cancellation / modular return | G131 `prefix_transport`, `suffix_transport`; G132 `adjacent_unit`; G135 `affine_return_iff`; G136 `clock_position_iff`; G137 `collision_lower` | Generic coprime/unit premises; full modular and prime-factor specialization analytical |
| Global non-descent | G98 `escape_equiv` | Equivalence with finite cutoff escape, not proof of escape |

No theorem here proves the Collatz conjecture. Source integrity is independent of proof validity; a fresh all-name audit is necessary. The incremental R30 repair is reported PASS; the full fresh audit is outstanding. A fully formalized analytical manuscript is not established by this ledger.

Additional directly relevant roots include G107–G108 and G112–G114 (response and critical cumulants), G118–G119 and G123/G126/G128 (future discrepancy, entropy and continuation bounds), G138–G139 (finite return observables), and G150–G151 (centered deletion components). G140–G144 are excluded; no extensive full cancellation interaction is claimed. See `PAPER1_SCOPE.json` for all roots and excluded modules.

## I.8 analytical NESS additions

Finite-horizon projective inconsistency, diagonal subsequential existence and the all-one shift-invariance obstruction, auxiliary Gibbs NESS construction and stationary entropy rate, coarse stationary flux aggregation and one-step irreversibility bound, Hatano–Sasa normalization and housekeeping decomposition, and the invariant probability obstruction on positive odd integers are analytical results, not new Lean certifications. G148 gives related adjoint normalization and G153 gives invariant-weight induction; neither is represented as a complete formal proof of these new integrated statements. Causal FDT still uses G154 only for the telescoping component.

## Local manuscript annotations
See `LOCAL_PROOF_REFERENCES.md` and `LOCAL_PROOF_REFERENCES.json` for the proof-by-proof local references in the manuscript. The manuscript uses concise G-number and declaration locators; the index resolves those locators to exact files and fully qualified names.

## I.15 arithmetic refinements and integer transfer

The three numbered results combine certified formal ingredients and analytical arguments; G155–G159 add 20 audited components.

| Printed result | Formal ingredients | Analytical addition |
|---|---|---|
| Elementary numerator count | G07 `translation_injective_fixed_total`, G44 `actual_denominator_rotation`, G74 `survivor_rotation_exists` | Multiples count, uniform rate comparison, strict excess of elementary pressure bound |
| Restricted pressure | G96 `compose_assoc`, G44 `actual_bucket_bound`, G74 `survivor_rotation_exists`, G76 `survivorFluid_maximizes` | Primitive fixed-composition count, fluid pressure preservation, repetition witness and frozen-pressure criterion |
| Finite-interval Haar transfer | G12 `exact_cylinder`, G97 `trace_affine`, G80 `gap_budget_of_log_bound` | Exact interval discrepancy, polynomial first-failure guard (opposite-sign logarithmic form), weighted integer pressure and denominator concentration |

The audited extension preserves the previous 141 modules and adds five modules. The analytical bridges remain explicitly identified.

## R31 arithmetic extension

See [the extension scope](R31_SCOPE.md) and [local references](LOCAL_PROOF_REFERENCES.md) for G155–G159. The audit certifies the named declarations, not every analytic argument used to assemble the manuscript theorems.
