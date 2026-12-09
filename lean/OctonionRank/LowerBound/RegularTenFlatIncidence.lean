import OctonionRank.LowerBound.RegularTenFlatCoords
import OctonionRank.LowerBound.RegularTenFlatStages

/-! The incidence forced when both polar images have a common factor: the plus factor `a` and
the minus factor `b` satisfy `a · b = 0`, and the map `X v = ∑ αₜ(v) rₜ rₜᵀ` has a nonzero kernel,
contained in `{v | AP(v) = a ∧ u, u · b = 0}`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem perpVec_apply (a : Vec 4 F) (i₀ j m : Fin 4) :
    perpVec a i₀ j m = (if m = j then a i₀ else 0) - (if m = i₀ then a j else 0) := by
  simp [perpVec, Pi.single_apply]

/-- The coordinate `i₀.succAbove j₁` of a combination of the standard perpendiculars. -/
theorem perpVec_sum_coord (a : Vec 4 F) (i₀ : Fin 4) (c : Fin 3 → F) (j₁ : Fin 3) :
    (∑ j, c j • perpVec a i₀ (i₀.succAbove j)) (i₀.succAbove j₁) = c j₁ * a i₀ := by
  rw [Finset.sum_apply, Finset.sum_eq_single j₁]
  · simp [perpVec_apply, Fin.succAbove_ne]
  · intro j _ hj
    simp only [Pi.smul_apply, smul_eq_mul, perpVec_apply, Fin.succAbove_ne, if_false, sub_zero]
    rw [if_neg (fun h => hj (Fin.succAbove_right_injective h).symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem perpVec_linearIndependent {a : Vec 4 F} {i₀ : Fin 4} (hi₀ : a i₀ ≠ 0) :
    LinearIndependent F (fun j : Fin 3 => perpVec a i₀ (i₀.succAbove j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j₁
  have h := perpVec_sum_coord a i₀ c j₁
  rw [hc, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hi₀

theorem bil_sum_three_left (M : Matrix (Fin 4) (Fin 4) F) (c : Fin 3 → F) (g : Fin 3 → Vec 4 F)
    (v : Vec 4 F) : bil M (∑ j, c j • g j) v = ∑ j, c j * bil M (g j) v := by
  simp only [Fin.sum_univ_three, bil_add_left, bil_smul_left]

theorem bil_sum_three_right (M : Matrix (Fin 4) (Fin 4) F) (c : Fin 3 → F) (g : Fin 3 → Vec 4 F)
    (u : Vec 4 F) : bil M u (∑ j, c j • g j) = ∑ j, c j * bil M u (g j) := by
  simp only [Fin.sum_univ_three, bil_add_right, bil_smul_right]

theorem dot_single_left' {n : ℕ} (a : Vec n F) (i : Fin n) : dot (Pi.single i 1) a = a i := by
  rw [dot_comm', dot_single_right]

/-- Three independent vectors orthogonal to `κ ≠ 0` span its orthogonal hyperplane. -/
theorem exists_coeff_of_perp {g : Fin 3 → Vec 4 F} (hg : LinearIndependent F g) {κ : Vec 4 F}
    (hκ : κ ≠ 0) (hgκ : ∀ j, dot (g j) κ = 0) {ψ : Vec 4 F} (hψ : dot ψ κ = 0) :
    ∃ d : Fin 3 → F, ψ = ∑ j, d j • g j := by
  let R : Matrix (Fin 4) (Fin 4) F := Matrix.of ![g 0, g 1, g 2, ψ]
  have hR : R.mulVec κ = 0 := by
    funext i
    fin_cases i
    exacts [hgκ 0, hgκ 1, hgκ 2, hψ]
  have hdet : R.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨κ, hκ, hR⟩
  obtain ⟨e, he, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hrel : e 0 • g 0 + e 1 • g 1 + e 2 • g 2 + e 3 • ψ = 0 := by
    funext k
    have := congrFun hvec k
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, R, Matrix.of_apply] at this
    simpa using this
  have he3 : e 3 ≠ 0 := by
    intro h3
    rw [h3, zero_smul, add_zero] at hrel
    have hz := Fintype.linearIndependent_iff.mp hg ![e 0, e 1, e 2] (by
      simpa [Fin.sum_univ_three] using hrel)
    apply he
    funext i
    fin_cases i
    exacts [hz 0, hz 1, hz 2, h3]
  refine ⟨fun j => -(e 3)⁻¹ * e j.castSucc, ?_⟩
  funext k
  have hk := congrFun hrel k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  simp only [show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl]
  field_simp
  linear_combination hk

theorem starVanish_of_smul {κ κ' : Vec 4 F} {c : F} (hc : c ≠ 0) (hκ' : κ' = c • κ)
    {N : Matrix (Fin 4) (Fin 4) F} (h : StarVanish κ N) : StarVanish κ' N := by
  intro φ ψ hφ hψ
  have e (χ : Vec 4 F) (hχ : dot χ κ' = 0) : dot χ κ = 0 := by
    rw [hκ'] at hχ
    have : dot χ (c • κ) = c * dot χ κ := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left hc
  exact h φ ψ (e φ hφ) (e ψ hψ)

/-- Transfer of star membership along a side identity `B = γ X γᵀ` on `a^⊥`. -/
theorem star_transfer [CharP F 2] {a : Vec 4 F} (ha : a ≠ 0)
    (B X : Vec 6 F → Matrix (Fin 4) (Fin 4) F) (hB : ∀ v, IsAltMatrix (B v))
    (honto : ∀ M, IsAltMatrix M → ∃ v, B v = M) (γ : Vec 4 F → Vec 4 F)
    (hγ : ∀ φ ψ, dot φ a = 0 → dot ψ a = 0 → ∀ v, bil (B v) φ ψ = bil (X v) (γ φ) (γ ψ)) :
    ∃ κ : Vec 4 F, κ ≠ 0 ∧ ∀ v, StarVanish a (B v) ↔ StarVanish κ (X v) := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord ha
  let φ : Fin 3 → Vec 4 F := fun j => perpVec a i₀ (i₀.succAbove j)
  let g : Fin 3 → Vec 4 F := fun j => γ (φ j)
  have hφa : ∀ j, dot (φ j) a = 0 := fun j => dot_perpVec a i₀ _
  -- independence of the images
  have hg : LinearIndependent F g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₁
    have hall : ∀ M, IsAltMatrix M → ∀ k, bil M (∑ j, c j • φ j) (φ k) = 0 := by
      intro M hM k
      obtain ⟨v, rfl⟩ := honto M hM
      rw [bil_sum_three_left]
      have : ∀ j, bil (B v) (φ j) (φ k) = bil (X v) (g j) (g k) :=
        fun j => hγ _ _ (hφa j) (hφa k) v
      simp only [this]
      rw [← bil_sum_three_left, hc, bil_zero_left]
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ j₁ := by
      fin_cases j₁
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
    let m := i₀.succAbove j₁
    let n := i₀.succAbove k
    have hmn : m ≠ n := fun h => hk (Fin.succAbove_right_injective h).symm
    have h := hall (wedge (Pi.single m 1) (Pi.single n 1)) (wedge_isAlt _ _) k
    rw [bil_wedge, dot_single_left', dot_single_left', dot_comm', dot_single_left',
      dot_comm', dot_single_left'] at h
    have h1 : φ k n = a i₀ := by simp [φ, perpVec_apply, n, Fin.succAbove_ne]
    have h2 : φ k m = 0 := by simp [φ, perpVec_apply, m, n, hmn, Fin.succAbove_ne]
    have h3 : (∑ j, c j • φ j) m = c j₁ * a i₀ := perpVec_sum_coord a i₀ c j₁
    rw [h1, h2, h3] at h
    have : a i₀ * a i₀ * c j₁ = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (mul_self_eq_zero.mp h') hi₀
    · exact h'
  -- a normal vector to the images
  have hspan : finrank F (Submodule.span F (Set.range g)) < 4 := by
    have h := finrank_range_le_card (R := F) g
    rw [Fintype.card_fin] at h
    change finrank F (Submodule.span F (Set.range g)) ≤ 3 at h
    omega
  obtain ⟨κ, hκ, hκg⟩ := exists_dot_orthogonal_vec _ hspan
  have hgκ : ∀ j, dot (g j) κ = 0 := fun j => by
    rw [dot_comm']; exact hκg _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨κ, hκ, fun v => ⟨fun hS => ?_, fun hS => ?_⟩⟩
  · intro ψ ψ' hψ hψ'
    obtain ⟨d, rfl⟩ := exists_coeff_of_perp hg hκ hgκ hψ
    obtain ⟨d', rfl⟩ := exists_coeff_of_perp hg hκ hgκ hψ'
    rw [bil_sum_three_left]
    apply Finset.sum_eq_zero; intro j _
    rw [bil_sum_three_right]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro k _
    rw [← hγ _ _ (hφa j) (hφa k) v, hS _ _ (hφa j) (hφa k), mul_zero]
  · apply (starVanish_iff ha (hB v)).mpr
    apply exists_wedge_of_perp hi₀ (hB v)
    intro j k
    by_cases hj : j = i₀
    · rw [hj, perpVec_self, bil_zero_left]
    by_cases hk : k = i₀
    · rw [hk, perpVec_self, bil_eq]; simp [dot]
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    rw [hγ _ _ (dot_perpVec a i₀ _) (dot_perpVec a i₀ _) v]
    exact hS _ _ (hgκ j') (hgκ k')

theorem zornAltPlus_eq_zero {v : Vec 6 F} (h : zornAltPlus v = 0) : v = 0 := by
  have e (i j : Fin 4) : zornAltPlus v i j = 0 := by rw [h]; rfl
  funext k
  fin_cases k
  · simpa [zornAltPlus] using e 2 3
  · simpa [zornAltPlus] using e 3 1
  · simpa [zornAltPlus] using e 1 2
  · simpa [zornAltPlus] using e 0 1
  · simpa [zornAltPlus] using e 0 2
  · simpa [zornAltPlus] using e 0 3

theorem zornAltPlus_zero : zornAltPlus (0 : Vec 6 F) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zornAltPlus]

theorem zornAltPlus_linear (c d : F) (v v' : Vec 6 F) :
    zornAltPlus (c • v - d • v') = c • zornAltPlus v - d • zornAltPlus v' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zornAltPlus] <;> ring

theorem wedge_linear (a u u' : Vec 4 F) (c d : F) :
    c • wedge a u - d • wedge a u' = wedge a (c • u - d • u') := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, wedge_apply, Pi.sub_apply,
    Pi.smul_apply]
  ring

namespace RegularPairedData

variable (P : RegularPairedData F)

/-- The incidence of two common factors. -/
theorem commonFactor_incidence [CharP F 2] [IsAlgClosed F] {a b : Vec 4 F} (ha : a ≠ 0)
    (hcfP : ∀ t, PairIndependent (P.x t) (P.y t) → a ∈ Submodule.span F {P.x t, P.y t})
    (hb : b ≠ 0)
    (hcfM : ∀ t, PairIndependent (P.x' t) (P.y' t) → b ∈ Submodule.span F {P.x' t, P.y' t}) :
    dot a b = 0 ∧ (∃ v : Vec 6 F, v ≠ 0 ∧ P.X v = 0) ∧
      ∀ v, P.X v = 0 → ∃ u, dot u b = 0 ∧ zornAltPlus v = wedge a u := by
  obtain ⟨γP, hγP⟩ := P.side_root P.plusSide rfl ha hcfP
  obtain ⟨γM, hγM⟩ := P.side_root P.minusSide rfl hb hcfM
  obtain ⟨κP, hκP, hTP⟩ := star_transfer ha zornAltPlus P.X zornAltPlus_isAlt
    (fun M hM => zornAltPlus_onto hM) γP hγP
  obtain ⟨κM, hκM, hTM⟩ := star_transfer hb zornAltMinus P.X zornAltMinus_isAlt
    (fun M hM => zornAltMinus_onto hM) γM hγM
  -- consequences
  have K1 : ∀ v, StarVanish κP (P.X v) → ∃ u, zornAltPlus v = wedge a u := fun v h =>
    (starVanish_iff ha (zornAltPlus_isAlt v)).mp ((hTP v).mpr h)
  have K2 : ∀ v, StarVanish κM (P.X v) → (zornAltPlus v).mulVec b = 0 := by
    intro v h
    have h' := (hTM v).mpr h
    rw [zornAltMinus_eq_hodge] at h'
    exact mulVec_eq_zero_of_hodge_star hb (zornAltPlus_isAlt v) h'
  have K3 : ∀ v u, dot a b = 0 → dot u b = 0 → zornAltPlus v = wedge a u →
      StarVanish κP (P.X v) ∧ StarVanish κM (P.X v) := by
    intro v u hab hub hv
    refine ⟨(hTP v).mp (by rw [hv]; exact starVanish_wedge a u), (hTM v).mp ?_⟩
    rw [zornAltMinus_eq_hodge, hv]
    exact hodge_wedge_star hb hab hub
  have hker : ∀ v, P.X v = 0 → ∃ u, zornAltPlus v = wedge a u ∧ (wedge a u).mulVec b = 0 := by
    intro v hv
    obtain ⟨u, hu⟩ := K1 v (by rw [hv]; exact starVanish_zero κP)
    exact ⟨u, hu, by rw [← hu]; exact K2 v (by rw [hv]; exact starVanish_zero κM)⟩
  -- the kernel is nonzero
  have hnonzero : ∃ v : Vec 6 F, v ≠ 0 ∧ P.X v = 0 := by
    by_contra hcon
    push_neg at hcon
    have hinj : ∀ v v', P.X v = P.X v' → v = v' := by
      intro v v' h
      by_contra hne
      apply hcon (v - v') (sub_ne_zero.mpr hne)
      rw [← P.XLin_apply, map_sub, P.XLin_apply, P.XLin_apply, h, sub_self]
    by_cases hab : dot a b = 0
    · by_cases hκ : PairIndependent κP κM
      · obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord hb
        let q : Fin 3 → Vec 4 F := fun k => perpVec b j₀ (j₀.succAbove k)
        have hq : ∀ k, dot (q k) b = 0 := fun k => dot_perpVec b j₀ _
        have hV : ∀ k, ∃ V : Vec 6 F, zornAltPlus V = wedge a (q k) :=
          fun k => zornAltPlus_onto (wedge_isAlt a (q k))
        choose V hV using hV
        have hc : ∀ k, ∃ c : F, P.X (V k) = c • wedge κP κM := by
          intro k
          obtain ⟨h1, h2⟩ := K3 (V k) (q k) hab (hq k) (hV k)
          exact star_inter hκ (P.X_isAlt _) h1 h2
        choose c hc using hc
        -- every `q k` lies in a fixed plane through `a`
        have hplane : ∃ y : Vec 4 F, ∀ k, q k ∈ Submodule.span F {a, y} := by
          by_cases hall : ∀ k, c k = 0
          · refine ⟨0, fun k => ?_⟩
            have hX : P.X (V k) = P.X 0 := by
              rw [hc k, hall k, zero_smul, ← P.XLin_apply, map_zero]
            have hV0 : V k = 0 := hinj _ _ hX
            have hw : wedge a (q k) = 0 := by
              rw [← hV k, hV0]; exact zornAltPlus_zero
            obtain ⟨s, hs⟩ := proportional_of_polarPart_eq_zero ha hw
            rw [hs]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · push_neg at hall
            obtain ⟨k₀, hk₀⟩ := hall
            refine ⟨q k₀, fun k => ?_⟩
            have hX : P.X (c k₀ • V k - c k • V k₀) = P.X 0 := by
              rw [← P.XLin_apply, ← P.XLin_apply, map_sub, map_smul, map_smul, map_zero,
                P.XLin_apply, P.XLin_apply, hc k, hc k₀, smul_smul, smul_smul, mul_comm,
                sub_self]
            have h0 := hinj _ _ hX
            have hz : zornAltPlus (c k₀ • V k - c k • V k₀) = 0 := by
              rw [h0]; exact zornAltPlus_zero
            rw [zornAltPlus_linear, hV k, hV k₀, wedge_linear] at hz
            obtain ⟨s, hs⟩ := proportional_of_polarPart_eq_zero ha hz
            have : q k = (c k₀)⁻¹ • (s • a + c k • q k₀) := by
              rw [← hs]; funext i
              simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
              field_simp
              ring
            rw [this]
            apply Submodule.smul_mem
            apply Submodule.add_mem
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        obtain ⟨y, hy⟩ := hplane
        have hle : Submodule.span F (Set.range q) ≤ Submodule.span F {a, y} := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact hy k
        have h3 : finrank F (Submodule.span F (Set.range q)) = 3 := by
          rw [finrank_span_eq_card (perpVec_linearIndependent hj₀)]
          simp
        have h2 : finrank F (Submodule.span F ({a, y} : Set (Vec 4 F))) ≤ 2 := by
          classical
          have h := finrank_span_finset_le_card (R := F) ({a, y} : Finset (Vec 4 F))
          rw [Finset.coe_insert, Finset.coe_singleton] at h
          have hc2 : ({a, y} : Finset (Vec 4 F)).card ≤ 2 := Finset.card_insert_le _ _
          change finrank F (Submodule.span F ({a, y} : Set (Vec 4 F))) ≤ _ at h
          omega
        have := Submodule.finrank_mono hle
        omega
      · -- the two normal vectors are proportional
        have hpol := (not_pairIndependent_iff_polarPart hκP).mp hκ
        obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero hκP hpol
        have hc0 : c ≠ 0 := by rintro rfl; apply hκM; rw [hc, zero_smul]
        obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord hb
        obtain ⟨V, hV⟩ := zornAltPlus_onto (wedge_isAlt a (Pi.single j₀ 1))
        have h1 : StarVanish κP (P.X V) := (hTP V).mp (by rw [hV]; exact starVanish_wedge _ _)
        have h2 := K2 V (starVanish_of_smul hc0 hc h1)
        rw [hV, wedge_mulVec, hab, zero_smul, add_zero, dot_single_left'] at h2
        apply ha
        funext i
        have := congrFun h2 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hj₀
    · -- surjectivity of `X` onto the alternating matrices
      have hrange : LinearMap.range P.XLin = altSubmodule F := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨v, rfl⟩
          exact (mem_altSubmodule _).mpr (P.X_isAlt v)
        · rw [LinearMap.finrank_range_of_inj (fun v v' h => hinj v v' h), finrank_altSubmodule,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hsurj : ∀ N, IsAltMatrix N → ∃ v, P.X v = N := by
        intro N hN
        have : N ∈ LinearMap.range P.XLin := by
          rw [hrange]; exact (mem_altSubmodule _).mpr hN
        obtain ⟨v, hv⟩ := this
        exact ⟨v, hv⟩
      obtain ⟨N, hN0, hNalt, hNP, hNM⟩ : ∃ N : Matrix (Fin 4) (Fin 4) F, N ≠ 0 ∧ IsAltMatrix N ∧
          StarVanish κP N ∧ StarVanish κM N := by
        by_cases hκ : PairIndependent κP κM
        · refine ⟨wedge κP κM, polarPart_ne_zero_of_pairIndependent hκ, wedge_isAlt _ _,
            starVanish_wedge _ _, ?_⟩
          rw [wedge_comm]; exact starVanish_wedge _ _
        · obtain ⟨m, hm⟩ := exists_pairIndependent_right hκP
          have hpol := (not_pairIndependent_iff_polarPart hκP).mp hκ
          obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero hκP hpol
          have hc0 : c ≠ 0 := by rintro rfl; apply hκM; rw [hc, zero_smul]
          exact ⟨wedge κP m, polarPart_ne_zero_of_pairIndependent hm, wedge_isAlt _ _,
            starVanish_wedge _ _, starVanish_of_smul hc0 hc (starVanish_wedge _ _)⟩
      obtain ⟨v, rfl⟩ := hsurj N hNalt
      obtain ⟨u, hu⟩ := K1 v hNP
      have hm := K2 v hNM
      rw [hu] at hm
      have hw := wedge_eq_zero_of_mulVec hab hm
      have hv0 : v = 0 := zornAltPlus_eq_zero (by rw [hu, hw])
      apply hN0
      rw [hv0, ← P.XLin_apply, map_zero]
  have hab : dot a b = 0 := by
    by_contra hab
    obtain ⟨v, hv0, hv⟩ := hnonzero
    obtain ⟨u, hu, hm⟩ := hker v hv
    exact hv0 (zornAltPlus_eq_zero (by rw [hu, wedge_eq_zero_of_mulVec hab hm]))
  refine ⟨hab, hnonzero, fun v hv => ?_⟩
  obtain ⟨u, hu, hm⟩ := hker v hv
  refine ⟨u, ?_, hu⟩
  rw [wedge_mulVec, hab, zero_smul, add_zero] at hm
  obtain ⟨i, hi⟩ := exists_ne_zero_coord ha
  have := congrFun hm i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_right hi

end RegularPairedData

/-- Incidence for a canonical regular ten-label flat whose two sides both have common
factors: the factors are orthogonal and `X` has a nonzero kernel, every kernel vector having
plus form `a ∧ u` with `u ⊥ b`. -/
theorem regularTenFlat_commonFactor_incidence [CharP F 2] [IsAlgClosed F]
    {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}
    (h : ZornRegularTenFlatCanonical d T)
    (hP : (regularTenFlatPairedData h).plusSide.CommonFactor F)
    (hM : (regularTenFlatPairedData h).minusSide.CommonFactor F) :
    ∃ a b : Vec 4 F, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ t, PairIndependent ((regularTenFlatPairedData h).x t)
        ((regularTenFlatPairedData h).y t) →
        a ∈ Submodule.span F {(regularTenFlatPairedData h).x t, (regularTenFlatPairedData h).y t}) ∧
      (∀ t, PairIndependent ((regularTenFlatPairedData h).x' t)
        ((regularTenFlatPairedData h).y' t) →
        b ∈ Submodule.span F
          {(regularTenFlatPairedData h).x' t, (regularTenFlatPairedData h).y' t}) ∧
      dot a b = 0 ∧ (∃ v : Vec 6 F, v ≠ 0 ∧ (regularTenFlatPairedData h).X v = 0) ∧
      ∀ v, (regularTenFlatPairedData h).X v = 0 →
        ∃ u, dot u b = 0 ∧ zornAltPlus v = wedge a u := by
  obtain ⟨-, a, ha, hcfP⟩ := hP
  obtain ⟨-, b, hb, hcfM⟩ := hM
  obtain ⟨hab, hker, hform⟩ :=
    (regularTenFlatPairedData h).commonFactor_incidence ha hcfP hb hcfM
  exact ⟨a, b, ha, hb, hcfP, hcfM, hab, hker, hform⟩

end OctonionRank
