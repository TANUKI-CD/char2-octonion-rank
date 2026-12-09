# Translating Gale defects into supported dimensions

`finrank_ker_inf_supported` identifies vectors of `ker G` supported on `J` with the kernel of the restricted matrix `G_J`. `finrank_map_diagonal_inf_supported` says that rescaling coordinates by nonzero constants preserves these dimensions, which is needed because `FormGrouping` rescales the forms. Hence `galeGroupLossG` and `galeGroupLossF` equal `galeLossB B J = dim(range B ∩ k^J)` and `galeLossC C J = dim(range Cᵀ ∩ k^J)`.

`formGroup_eq_labelGroup` and `formGroups_eq_image` show that the groups `formGroups α` of SingularSixCircuitPoleBound are exactly the fibres of the grouping map. `sum_formGroups`, `card_filter_formGroups`, and `group_vanish_iff` move sums, counts, and vanishing conditions between the two descriptions.
