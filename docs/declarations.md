# Lean declarations

The [results guide](results.md) relates the paper to these sources. Names below use the spelling at the declaration site. Each link opens its source line.

## [Palomar.Solution](../Palomar/Solution.lean)

**Theorems and lemmas**

[`volume_formula`](../Palomar/Solution.lean#L19) · [`floor_bounds`](../Palomar/Solution.lean#L25) · [`simple`](../Palomar/Solution.lean#L31) · [`robust`](../Palomar/Solution.lean#L36) · [`deterministic`](../Palomar/Solution.lean#L41) · [`stability_iff`](../Palomar/Solution.lean#L57) · [`covering`](../Palomar/Solution.lean#L65) · [`inheritance`](../Palomar/Solution.lean#L74) · [`weighted_mass`](../Palomar/Solution.lean#L86) · [`weighted_equality`](../Palomar/Solution.lean#L91) · [`weighted_ratio`](../Palomar/Solution.lean#L98) · [`binary_sharp`](../Palomar/Solution.lean#L104) · [`binary_ratio`](../Palomar/Solution.lean#L111) · [`binary_degree`](../Palomar/Solution.lean#L118) · [`binary_sparse`](../Palomar/Solution.lean#L125) · [`star_grids`](../Palomar/Solution.lean#L132) · [`weighted_square`](../Palomar/Solution.lean#L145) · [`order_count`](../Palomar/Solution.lean#L156) · [`meet_bound`](../Palomar/Solution.lean#L161) · [`rook_grids`](../Palomar/Solution.lean#L166) · [`prism`](../Palomar/Solution.lean#L176)

## [LeidenQuality.Aggregate](../LeidenQuality/Aggregate.lean)

**Definitions**

[`liftSet`](../LeidenQuality/Aggregate.lean#L14) · [`quotientWeight`](../LeidenQuality/Aggregate.lean#L16)

**Theorems and lemmas**

[`sum_lift`](../LeidenQuality/Aggregate.lean#L20) · [`cut_lift`](../LeidenQuality/Aggregate.lean#L27) · [`lift_block`](../LeidenQuality/Aggregate.lean#L37) · [`SubsetOptimal.aggregate`](../LeidenQuality/Aggregate.lean#L41)

## [LeidenQuality.Base](../LeidenQuality/Base.lean)

**Definitions**

[`keep`](../LeidenQuality/Base.lean#L22) · [`total`](../LeidenQuality/Base.lean#L25) · [`score`](../LeidenQuality/Base.lean#L27) · [`insertBlock`](../LeidenQuality/Base.lean#L29) · [`stable`](../LeidenQuality/Base.lean#L32)

**Theorems and lemmas**

[`pairIdentity`](../LeidenQuality/Base.lean#L37) · [`meet_bound`](../LeidenQuality/Base.lean#L61) · [`disagreement_bound`](../LeidenQuality/Base.lean#L77) · [`overlap_guarantee`](../LeidenQuality/Base.lean#L90)

## [LeidenQuality.Binary](../LeidenQuality/Binary.lean)

**Theorems and lemmas**

[`Dense.crossing`](../LeidenQuality/Binary.lean#L16) · [`Dense.block_edges`](../LeidenQuality/Binary.lean#L35) · [`small_penalty`](../LeidenQuality/Binary.lean#L68) · [`binary_mass`](../LeidenQuality/Binary.lean#L85) · [`binary_ratio`](../LeidenQuality/Binary.lean#L95) · [`binary_degree`](../LeidenQuality/Binary.lean#L104) · [`binary_sparse`](../LeidenQuality/Binary.lean#L126) · [`binary_size`](../LeidenQuality/Binary.lean#L137) · [`binary_sharp`](../LeidenQuality/Binary.lean#L151)

## [LeidenQuality.CPM](../LeidenQuality/CPM.lean)

**Definitions**

[`cpm`](../LeidenQuality/CPM.lean#L14)

**Theorems and lemmas**

[`degree_eq`](../LeidenQuality/CPM.lean#L17) · [`cpm_ratio`](../LeidenQuality/CPM.lean#L29)

## [LeidenQuality.Cells](../LeidenQuality/Cells.lean)

**Definitions**

[`Cliques`](../LeidenQuality/Cells.lean#L16) · [`mass`](../LeidenQuality/Cells.lean#L23) · [`signed`](../LeidenQuality/Cells.lean#L26)

**Theorems and lemmas**

[`favoured`](../LeidenQuality/Cells.lean#L32) · [`first_phase`](../LeidenQuality/Cells.lean#L88) · [`stopping`](../LeidenQuality/Cells.lean#L96) · [`concentration`](../LeidenQuality/Cells.lean#L144) · [`intermediate`](../LeidenQuality/Cells.lean#L153) · [`mixed`](../LeidenQuality/Cells.lean#L165) · [`nearly_full`](../LeidenQuality/Cells.lean#L182)

## [LeidenQuality.Cuts](../LeidenQuality/Cuts.lean)

**Definitions**

[`cut`](../LeidenQuality/Cuts.lean#L14) · [`Dense`](../LeidenQuality/Cuts.lean#L17) · [`Separated`](../LeidenQuality/Cuts.lean#L21) · [`SubsetOptimal`](../LeidenQuality/Cuts.lean#L24)

**Theorems and lemmas**

[`SubsetOptimal.separated`](../LeidenQuality/Cuts.lean#L30) · [`mem_own`](../LeidenQuality/Cuts.lean#L34) · [`own`](../LeidenQuality/Cuts.lean#L35) · [`inactive_singleton`](../LeidenQuality/Cuts.lean#L42) · [`inactive_pair`](../LeidenQuality/Cuts.lean#L53) · [`active_cases`](../LeidenQuality/Cuts.lean#L64) · [`score_fibres`](../LeidenQuality/Cuts.lean#L67) · [`Dense.refine_le`](../LeidenQuality/Cuts.lean#L74) · [`Dense.margin`](../LeidenQuality/Cuts.lean#L89)

## [LeidenQuality.Deterministic](../LeidenQuality/Deterministic.lean)

**Theorems and lemmas**

[`mass_pos`](../LeidenQuality/Deterministic.lean#L13) · [`window`](../LeidenQuality/Deterministic.lean#L17) · [`standard`](../LeidenQuality/Deterministic.lean#L36) · [`row_quality`](../LeidenQuality/Deterministic.lean#L41) · [`col_quality`](../LeidenQuality/Deterministic.lean#L49) · [`upper`](../LeidenQuality/Deterministic.lean#L58) · [`persistent`](../LeidenQuality/Deterministic.lean#L73) · [`all_orders`](../LeidenQuality/Deterministic.lean#L79) · [`exists_run`](../LeidenQuality/Deterministic.lean#L87) · [`fixed_step`](../LeidenQuality/Deterministic.lean#L95) · [`fixed_run`](../LeidenQuality/Deterministic.lean#L108) · [`all_refinements`](../LeidenQuality/Deterministic.lean#L118) · [`diagonal`](../LeidenQuality/Deterministic.lean#L126) · [`arbitrarily_bad`](../LeidenQuality/Deterministic.lean#L150)

## [LeidenQuality.Envelope](../LeidenQuality/Envelope.lean)

**Definitions**

[`flag`](../LeidenQuality/Envelope.lean#L13) · [`mask`](../LeidenQuality/Envelope.lean#L15) · [`exposure`](../LeidenQuality/Envelope.lean#L42)

**Theorems and lemmas**

[`mask_pos`](../LeidenQuality/Envelope.lean#L18) · [`mask_sum`](../LeidenQuality/Envelope.lean#L22) · [`mask_eq`](../LeidenQuality/Envelope.lean#L44) · [`exposure_eq`](../LeidenQuality/Envelope.lean#L53) · [`exposure_bound`](../LeidenQuality/Envelope.lean#L64) · [`envelope`](../LeidenQuality/Envelope.lean#L79) · [`GapGraph.range`](../LeidenQuality/Envelope.lean#L119) · [`weighted_ratio`](../LeidenQuality/Envelope.lean#L129) · [`uniform_ratio`](../LeidenQuality/Envelope.lean#L164)

## [LeidenQuality.Equality](../LeidenQuality/Equality.lean)

**Theorems and lemmas**

[`tight_edges`](../LeidenQuality/Equality.lean#L16) · [`tight_neighbors`](../LeidenQuality/Equality.lean#L36) · [`unique_neighbor`](../LeidenQuality/Equality.lean#L69) · [`star`](../LeidenQuality/Equality.lean#L83) · [`star_size`](../LeidenQuality/Equality.lean#L102) · [`classify`](../LeidenQuality/Equality.lean#L123) · [`weighted_equality`](../LeidenQuality/Equality.lean#L191) · [`weighted_mass_iff`](../LeidenQuality/Equality.lean#L223)

## [LeidenQuality.Examples](../LeidenQuality/Examples.lean)

**Definitions**

[`rest`](../LeidenQuality/Examples.lean#L11) · [`full`](../LeidenQuality/Examples.lean#L12) · [`column`](../LeidenQuality/Examples.lean#L13) · [`change`](../LeidenQuality/Examples.lean#L16)

**Theorems and lemmas**

[`cut_formula`](../LeidenQuality/Examples.lean#L19) · [`change_eq`](../LeidenQuality/Examples.lean#L27) · [`binary_dot`](../LeidenQuality/Examples.lean#L38) · [`rook_insertions`](../LeidenQuality/Examples.lean#L42) · [`prism_insertions`](../LeidenQuality/Examples.lean#L54) · [`rook_upper`](../LeidenQuality/Examples.lean#L60) · [`prism_upper`](../LeidenQuality/Examples.lean#L75) · [`column_value`](../LeidenQuality/Examples.lean#L83) · [`column_change`](../LeidenQuality/Examples.lean#L102) · [`prism_exact_ratio`](../LeidenQuality/Examples.lean#L120) · [`rook_exact_ratio`](../LeidenQuality/Examples.lean#L127) · [`partition_upper`](../LeidenQuality/Examples.lean#L136)

## [LeidenQuality.Extensions](../LeidenQuality/Extensions.lean)

**Definitions**

[`extra`](../LeidenQuality/Extensions.lean#L12)

**Theorems and lemmas**

[`core_bonus`](../LeidenQuality/Extensions.lean#L16) · [`bonus_cap`](../LeidenQuality/Extensions.lean#L37) · [`padded`](../LeidenQuality/Extensions.lean#L48) · [`path_transfer`](../LeidenQuality/Extensions.lean#L57) · [`sparse_columns`](../LeidenQuality/Extensions.lean#L67) · [`sparse_ratio`](../LeidenQuality/Extensions.lean#L87)

## [LeidenQuality.Extremal](../LeidenQuality/Extremal.lean)

**Theorems and lemmas**

[`robust`](../LeidenQuality/Extremal.lean#L16) · [`fixed_width`](../LeidenQuality/Extremal.lean#L43) · [`pair`](../LeidenQuality/Extremal.lean#L63) · [`attachment`](../LeidenQuality/Extremal.lean#L73) · [`split_loss`](../LeidenQuality/Extremal.lean#L82) · [`balanced`](../LeidenQuality/Extremal.lean#L95)

## [LeidenQuality.Four](../LeidenQuality/Four.lean)

**Definitions**

[`Vertex`](../LeidenQuality/Four.lean#L12) · [`graph`](../LeidenQuality/Four.lean#L14) · [`row`](../LeidenQuality/Four.lean#L21) · [`col`](../LeidenQuality/Four.lean#L22)

**Theorems and lemmas**

[`form`](../LeidenQuality/Four.lean#L17) · [`fibres`](../LeidenQuality/Four.lean#L24) · [`signed`](../LeidenQuality/Four.lean#L29) · [`stable`](../LeidenQuality/Four.lean#L33) · [`scores`](../LeidenQuality/Four.lean#L49) · [`arbitrarily_bad`](../LeidenQuality/Four.lean#L55)

## [LeidenQuality.Grid](../LeidenQuality/Grid.lean)

**Definitions**

[`Row`](../LeidenQuality/Grid.lean#L12) · [`Table`](../LeidenQuality/Grid.lean#L13) · [`mass`](../LeidenQuality/Grid.lean#L15) · [`dot`](../LeidenQuality/Grid.lean#L16) · [`varA`](../LeidenQuality/Grid.lean#L17) · [`cross`](../LeidenQuality/Grid.lean#L18) · [`within`](../LeidenQuality/Grid.lean#L19) · [`spread`](../LeidenQuality/Grid.lean#L71) · [`size`](../LeidenQuality/Grid.lean#L72) · [`between`](../LeidenQuality/Grid.lean#L73) · [`value`](../LeidenQuality/Grid.lean#L75) · [`gain2`](../LeidenQuality/Grid.lean#L107)

**Theorems and lemmas**

[`variance`](../LeidenQuality/Grid.lean#L22) · [`dot_le_mass`](../LeidenQuality/Grid.lean#L31) · [`dot_le_cap`](../LeidenQuality/Grid.lean#L38) · [`spread_le`](../LeidenQuality/Grid.lean#L44) · [`pair`](../LeidenQuality/Grid.lean#L55) · [`off_sum`](../LeidenQuality/Grid.lean#L77) · [`cross_bound`](../LeidenQuality/Grid.lean#L90) · [`insertion`](../LeidenQuality/Grid.lean#L109) · [`total_spread`](../LeidenQuality/Grid.lean#L118) · [`global`](../LeidenQuality/Grid.lean#L124)

## [LeidenQuality.HubGrid](../LeidenQuality/HubGrid.lean)

**Definitions**

[`Pt`](../LeidenQuality/HubGrid.lean#L15) · [`row`](../LeidenQuality/HubGrid.lean#L16) · [`col`](../LeidenQuality/HubGrid.lean#L17) · [`hub`](../LeidenQuality/HubGrid.lean#L18) · [`D`](../LeidenQuality/HubGrid.lean#L19) · [`U`](../LeidenQuality/HubGrid.lean#L20) · [`M`](../LeidenQuality/HubGrid.lean#L21) · [`deg`](../LeidenQuality/HubGrid.lean#L22) · [`A`](../LeidenQuality/HubGrid.lean#L23) · [`W`](../LeidenQuality/HubGrid.lean#L26) · [`Q`](../LeidenQuality/HubGrid.lean#L27) · [`Positive`](../LeidenQuality/HubGrid.lean#L128) · [`Window`](../LeidenQuality/HubGrid.lean#L134)

**Theorems and lemmas**

[`simple`](../LeidenQuality/HubGrid.lean#L30) · [`symmetric`](../LeidenQuality/HubGrid.lean#L41) · [`sum_row`](../LeidenQuality/HubGrid.lean#L46) · [`sum_col`](../LeidenQuality/HubGrid.lean#L53) · [`one_less`](../LeidenQuality/HubGrid.lean#L58) · [`raw_row`](../LeidenQuality/HubGrid.lean#L64) · [`degree`](../LeidenQuality/HubGrid.lean#L74) · [`volume`](../LeidenQuality/HubGrid.lean#L85) · [`mass`](../LeidenQuality/HubGrid.lean#L89) · [`signed_row`](../LeidenQuality/HubGrid.lean#L95) · [`signed_col`](../LeidenQuality/HubGrid.lean#L100) · [`score_sum`](../LeidenQuality/HubGrid.lean#L109) · [`row_score`](../LeidenQuality/HubGrid.lean#L113) · [`col_score`](../LeidenQuality/HubGrid.lean#L120) · [`dbounds`](../LeidenQuality/HubGrid.lean#L137) · [`inside`](../LeidenQuality/HubGrid.lean#L142) · [`outside`](../LeidenQuality/HubGrid.lean#L154) · [`favoured`](../LeidenQuality/HubGrid.lean#L191) · [`stable`](../LeidenQuality/HubGrid.lean#L209)

## [LeidenQuality.Incidence](../LeidenQuality/Incidence.lean)

**Definitions**

[`IsStar`](../LeidenQuality/Incidence.lean#L17)

**Theorems and lemmas**

[`cross`](../LeidenQuality/Incidence.lean#L22) · [`leaf_cut`](../LeidenQuality/Incidence.lean#L35) · [`split_cost`](../LeidenQuality/Incidence.lean#L48) · [`two_links`](../LeidenQuality/Incidence.lean#L84) · [`stable`](../LeidenQuality/Incidence.lean#L94) · [`least_offer`](../LeidenQuality/Incidence.lean#L184) · [`window_step`](../LeidenQuality/Incidence.lean#L193) · [`windows`](../LeidenQuality/Incidence.lean#L202) · [`private_first`](../LeidenQuality/Incidence.lean#L219)

## [LeidenQuality.Insertion](../LeidenQuality/Insertion.lean)

**Theorems and lemmas**

[`discrepancy`](../LeidenQuality/Insertion.lean#L13) · [`transfer`](../LeidenQuality/Insertion.lean#L21) · [`direction`](../LeidenQuality/Insertion.lean#L31) · [`contrast`](../LeidenQuality/Insertion.lean#L39) · [`means`](../LeidenQuality/Insertion.lean#L46) · [`certificate`](../LeidenQuality/Insertion.lean#L51) · [`rounding`](../LeidenQuality/Insertion.lean#L59) · [`affine_ratio`](../LeidenQuality/Insertion.lean#L71)

## [LeidenQuality.Leaves](../LeidenQuality/Leaves.lean)

**Definitions**

[`Threshold`](../LeidenQuality/Leaves.lean#L14) · [`step`](../LeidenQuality/Leaves.lean#L21) · [`filled`](../LeidenQuality/Leaves.lean#L24) · [`Visit`](../LeidenQuality/Leaves.lean#L53) · [`safe`](../LeidenQuality/Leaves.lean#L58) · [`early`](../LeidenQuality/Leaves.lean#L65) · [`star`](../LeidenQuality/Leaves.lean#L111) · [`clique`](../LeidenQuality/Leaves.lean#L112) · [`goodRanks`](../LeidenQuality/Leaves.lean#L159) · [`shiftEquiv`](../LeidenQuality/Leaves.lean#L161)

**Theorems and lemmas**

[`saturation`](../LeidenQuality/Leaves.lean#L28) · [`centre_stays`](../LeidenQuality/Leaves.lean#L43) · [`queue`](../LeidenQuality/Leaves.lean#L70) · [`move_centre`](../LeidenQuality/Leaves.lean#L84) · [`split_centre`](../LeidenQuality/Leaves.lean#L95) · [`move_leaves`](../LeidenQuality/Leaves.lean#L102) · [`singleton`](../LeidenQuality/Leaves.lean#L109) · [`star_max`](../LeidenQuality/Leaves.lean#L114) · [`block_upper`](../LeidenQuality/Leaves.lean#L128) · [`count_ranks`](../LeidenQuality/Leaves.lean#L167) · [`success`](../LeidenQuality/Leaves.lean#L174)

## [LeidenQuality.Lower](../LeidenQuality/Lower.lean)

**Definitions**

[`block`](../LeidenQuality/Lower.lean#L44) · [`active`](../LeidenQuality/Lower.lean#L45) · [`surplus`](../LeidenQuality/Lower.lean#L46)

**Theorems and lemmas**

[`local_lower`](../LeidenQuality/Lower.lean#L14) · [`sum_lower`](../LeidenQuality/Lower.lean#L48) · [`edges`](../LeidenQuality/Lower.lean#L78) · [`ratio`](../LeidenQuality/Lower.lean#L104)

## [LeidenQuality.Margin](../LeidenQuality/Margin.lean)

**Definitions**

[`GapGraph`](../LeidenQuality/Margin.lean#L71)

**Theorems and lemmas**

[`edge_ends`](../LeidenQuality/Margin.lean#L15) · [`clipped_lower`](../LeidenQuality/Margin.lean#L30) · [`GapGraph.nonneg`](../LeidenQuality/Margin.lean#L82) · [`binary_gap`](../LeidenQuality/Margin.lean#L88) · [`margin_lower`](../LeidenQuality/Margin.lean#L96)

## [LeidenQuality.Matching](../LeidenQuality/Matching.lean)

**Definitions**

[`Matched`](../LeidenQuality/Matching.lean#L38)

**Theorems and lemmas**

[`pair_cases`](../LeidenQuality/Matching.lean#L12) · [`in_label`](../LeidenQuality/Matching.lean#L45) · [`Matched.optimal`](../LeidenQuality/Matching.lean#L47) · [`uncovered_matching`](../LeidenQuality/Matching.lean#L89)

## [LeidenQuality.Moves](../LeidenQuality/Moves.lean)

**Definitions**

[`gain`](../LeidenQuality/Moves.lean#L12)

**Theorems and lemmas**

[`rook`](../LeidenQuality/Moves.lean#L14) · [`weighted_choice`](../LeidenQuality/Moves.lean#L21) · [`seed`](../LeidenQuality/Moves.lean#L28) · [`column_comparison`](../LeidenQuality/Moves.lean#L33) · [`tight`](../LeidenQuality/Moves.lean#L41) · [`floor`](../LeidenQuality/Moves.lean#L54) · [`matching`](../LeidenQuality/Moves.lean#L68) · [`row_cut`](../LeidenQuality/Moves.lean#L83) · [`target`](../LeidenQuality/Moves.lean#L89) · [`window`](../LeidenQuality/Moves.lean#L94) · [`sandwich`](../LeidenQuality/Moves.lean#L104) · [`zero_rook`](../LeidenQuality/Moves.lean#L121)

## [LeidenQuality.Orders](../LeidenQuality/Orders.lean)

**Definitions**

[`Order`](../LeidenQuality/Orders.lean#L14) · [`earlier`](../LeidenQuality/Orders.lean#L16) · [`rank`](../LeidenQuality/Orders.lean#L19) · [`ranks`](../LeidenQuality/Orders.lean#L31) · [`favorable`](../LeidenQuality/Orders.lean#L39) · [`relabel`](../LeidenQuality/Orders.lean#L42) · [`shuffle`](../LeidenQuality/Orders.lean#L48) · [`tailEq`](../LeidenQuality/Orders.lean#L71)

**Theorems and lemmas**

[`rank_lt`](../LeidenQuality/Orders.lean#L24) · [`change_owner`](../LeidenQuality/Orders.lean#L54) · [`same_count`](../LeidenQuality/Orders.lean#L65) · [`choices`](../LeidenQuality/Orders.lean#L78) · [`order_count`](../LeidenQuality/Orders.lean#L90) · [`safe_centres`](../LeidenQuality/Orders.lean#L99)

## [LeidenQuality.Padding](../LeidenQuality/Padding.lean)

**Definitions**

[`starRatio`](../LeidenQuality/Padding.lean#L36) · [`paddingRatio`](../LeidenQuality/Padding.lean#L59)

**Theorems and lemmas**

[`two_rows`](../LeidenQuality/Padding.lean#L16) · [`padded_stars`](../LeidenQuality/Padding.lean#L39) · [`padded_ratio`](../LeidenQuality/Padding.lean#L62) · [`star_comparison`](../LeidenQuality/Padding.lean#L105)

## [LeidenQuality.Pools](../LeidenQuality/Pools.lean)

**Definitions**

[`poolEvent`](../LeidenQuality/Pools.lean#L16) · [`takePool`](../LeidenQuality/Pools.lean#L81)

**Theorems and lemmas**

[`early_pool`](../LeidenQuality/Pools.lean#L19) · [`pool_bound`](../LeidenQuality/Pools.lean#L31) · [`takePool_eq`](../LeidenQuality/Pools.lean#L86) · [`pool_scores`](../LeidenQuality/Pools.lean#L95)

## [LeidenQuality.Realization](../LeidenQuality/Realization.lean)

**Definitions**

[`count`](../LeidenQuality/Realization.lean#L15) · [`adjacent`](../LeidenQuality/Realization.lean#L38) · [`pairs`](../LeidenQuality/Realization.lean#L41) · [`objective`](../LeidenQuality/Realization.lean#L74) · [`cols`](../LeidenQuality/Realization.lean#L75) · [`rows`](../LeidenQuality/Realization.lean#L76)

**Theorems and lemmas**

[`count_covers`](../LeidenQuality/Realization.lean#L18) · [`count_bounds`](../LeidenQuality/Realization.lean#L24) · [`count_binary`](../LeidenQuality/Realization.lean#L34) · [`pairs_eq`](../LeidenQuality/Realization.lean#L44) · [`count_identity`](../LeidenQuality/Realization.lean#L57) · [`cols_eq`](../LeidenQuality/Realization.lean#L78) · [`isolated_row`](../LeidenQuality/Realization.lean#L85) · [`rows_eq`](../LeidenQuality/Realization.lean#L96) · [`rook_optimal`](../LeidenQuality/Realization.lean#L103) · [`prism_optimal`](../LeidenQuality/Realization.lean#L114)

## [LeidenQuality.Regular](../LeidenQuality/Regular.lean)

**Definitions**

[`signedCut`](../LeidenQuality/Regular.lean#L14) · [`degree`](../LeidenQuality/Regular.lean#L40) · [`penalty`](../LeidenQuality/Regular.lean#L41) · [`rowScore`](../LeidenQuality/Regular.lean#L42) · [`colScore`](../LeidenQuality/Regular.lean#L43)

**Theorems and lemmas**

[`all_cuts`](../LeidenQuality/Regular.lean#L19) · [`parameters`](../LeidenQuality/Regular.lean#L45) · [`sharp`](../LeidenQuality/Regular.lean#L80)

## [LeidenQuality.Resolution](../LeidenQuality/Resolution.lean)

**Definitions**

[`degree`](../LeidenQuality/Resolution.lean#L14) · [`matrix`](../LeidenQuality/Resolution.lean#L15) · [`quality`](../LeidenQuality/Resolution.lean#L17)

**Theorems and lemmas**

[`normalization`](../LeidenQuality/Resolution.lean#L20) · [`separated_bound`](../LeidenQuality/Resolution.lean#L29) · [`upper`](../LeidenQuality/Resolution.lean#L50) · [`guarantees`](../LeidenQuality/Resolution.lean#L60) · [`hub_matrix`](../LeidenQuality/Resolution.lean#L68) · [`hub_quality`](../LeidenQuality/Resolution.lean#L73) · [`maximum`](../LeidenQuality/Resolution.lean#L79) · [`deterministic`](../LeidenQuality/Resolution.lean#L100)

## [LeidenQuality.Sparsity](../LeidenQuality/Sparsity.lean)

**Definitions**

[`posWeight`](../LeidenQuality/Sparsity.lean#L12)

**Theorems and lemmas**

[`GapGraph.sign`](../LeidenQuality/Sparsity.lean#L15) · [`cover`](../LeidenQuality/Sparsity.lean#L23) · [`cover_bound`](../LeidenQuality/Sparsity.lean#L49) · [`degree_ratio`](../LeidenQuality/Sparsity.lean#L74) · [`sparse_ratio`](../LeidenQuality/Sparsity.lean#L85)

## [LeidenQuality.Star](../LeidenQuality/Star.lean)

**Definitions**

[`Pt`](../LeidenQuality/Star.lean#L13) · [`row`](../LeidenQuality/Star.lean#L14) · [`col`](../LeidenQuality/Star.lean#L15) · [`hub`](../LeidenQuality/Star.lean#L17) · [`adj`](../LeidenQuality/Star.lean#L19)

**Theorems and lemmas**

[`simple`](../LeidenQuality/Star.lean#L23) · [`sum_row`](../LeidenQuality/Star.lean#L37) · [`sum_col`](../LeidenQuality/Star.lean#L44) · [`card_row`](../LeidenQuality/Star.lean#L49) · [`hub_mass`](../LeidenQuality/Star.lean#L53) · [`sums`](../LeidenQuality/Star.lean#L61) · [`dense`](../LeidenQuality/Star.lean#L89) · [`stable_rows`](../LeidenQuality/Star.lean#L117) · [`rows_value`](../LeidenQuality/Star.lean#L136) · [`columns_value`](../LeidenQuality/Star.lean#L147) · [`star_gap`](../LeidenQuality/Star.lean#L159) · [`varying`](../LeidenQuality/Star.lean#L174)

## [LeidenQuality.Threshold](../LeidenQuality/Threshold.lean)

**Definitions**

[`last`](../LeidenQuality/Threshold.lean#L15) · [`merge`](../LeidenQuality/Threshold.lean#L18)

**Theorems and lemmas**

[`pair_rows`](../LeidenQuality/Threshold.lean#L20) · [`last_eq`](../LeidenQuality/Threshold.lean#L27) · [`offer_bound`](../LeidenQuality/Threshold.lean#L35) · [`prefer_last`](../LeidenQuality/Threshold.lean#L69) · [`leads`](../LeidenQuality/Threshold.lean#L119) · [`fragment`](../LeidenQuality/Threshold.lean#L125) · [`diff_cut`](../LeidenQuality/Threshold.lean#L142) · [`swap_cut`](../LeidenQuality/Threshold.lean#L148) · [`split_bound`](../LeidenQuality/Threshold.lean#L154) · [`sufficient`](../LeidenQuality/Threshold.lean#L176) · [`stability_iff`](../LeidenQuality/Threshold.lean#L237) · [`covering`](../LeidenQuality/Threshold.lean#L267)

## [LeidenQuality.Traps](../LeidenQuality/Traps.lean)

**Definitions**

[`Selection`](../LeidenQuality/Traps.lean#L11) · [`insertRows`](../LeidenQuality/Traps.lean#L13) · [`sparseMove`](../LeidenQuality/Traps.lean#L53)

**Theorems and lemmas**

[`inserted`](../LeidenQuality/Traps.lean#L16) · [`no_insertion`](../LeidenQuality/Traps.lean#L41) · [`prism_gap`](../LeidenQuality/Traps.lean#L47) · [`no_subset`](../LeidenQuality/Traps.lean#L56) · [`no_factor`](../LeidenQuality/Traps.lean#L92)

## [LeidenQuality.Visits](../LeidenQuality/Visits.lean)

**Definitions**

[`offer`](../LeidenQuality/Visits.lean#L14) · [`Visit`](../LeidenQuality/Visits.lean#L53) · [`Run`](../LeidenQuality/Visits.lean#L58) · [`Favoured`](../LeidenQuality/Visits.lean#L67) · [`Good`](../LeidenQuality/Visits.lean#L78) · [`Leads`](../LeidenQuality/Visits.lean#L93) · [`Strict`](../LeidenQuality/Visits.lean#L305)

**Theorems and lemmas**

[`as_sum`](../LeidenQuality/Visits.lean#L17) · [`delta`](../LeidenQuality/Visits.lean#L25) · [`single`](../LeidenQuality/Visits.lean#L82) · [`member`](../LeidenQuality/Visits.lean#L88) · [`Favoured.leads`](../LeidenQuality/Visits.lean#L107) · [`own_nonneg`](../LeidenQuality/Visits.lean#L118) · [`own_bound`](../LeidenQuality/Visits.lean#L130) · [`singleton_offer`](../LeidenQuality/Visits.lean#L137) · [`best`](../LeidenQuality/Visits.lean#L145) · [`hub_move`](../LeidenQuality/Visits.lean#L165) · [`extend`](../LeidenQuality/Visits.lean#L192) · [`step`](../LeidenQuality/Visits.lean#L235) · [`trace`](../LeidenQuality/Visits.lean#L256) · [`forced`](../LeidenQuality/Visits.lean#L271) · [`run_exists`](../LeidenQuality/Visits.lean#L282) · [`score_same`](../LeidenQuality/Visits.lean#L299) · [`stable`](../LeidenQuality/Visits.lean#L311)

## [LeidenQuality.Weighted](../LeidenQuality/Weighted.lean)

**Definitions**

[`supportSize`](../LeidenQuality/Weighted.lean#L15)

**Theorems and lemmas**

[`cpm_cut`](../LeidenQuality/Weighted.lean#L20) · [`star_cost`](../LeidenQuality/Weighted.lean#L41) · [`leaf`](../LeidenQuality/Weighted.lean#L87) · [`adjacent`](../LeidenQuality/Weighted.lean#L106) · [`compensation`](../LeidenQuality/Weighted.lean#L118) · [`exists_clip`](../LeidenQuality/Weighted.lean#L153) · [`clip_bound`](../LeidenQuality/Weighted.lean#L204) · [`block_mass`](../LeidenQuality/Weighted.lean#L213) · [`weighted_piece`](../LeidenQuality/Weighted.lean#L234) · [`weighted_mass`](../LeidenQuality/Weighted.lean#L271)
