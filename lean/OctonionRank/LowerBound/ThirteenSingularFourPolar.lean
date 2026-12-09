import OctonionRank.LowerBound.ThirteenSingularFourWedge
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas

/-! Polar forms of the summand quadrics of a wedge decomposition, Frobenius independence of
squares, and the resulting dimension count inside the three-dimensional quadric span. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The polar form `(x, y) ↦ a x b y + a y b x` of the product of two linear forms. -/
def productPolar (a b : Dual F (Vec 4 F)) : Vec 4 F → Vec 4 F → F :=
  fun x y => a x * b y + a y * b x

/-- Polarization of a function on `F⁴`, as a linear map. -/
def quadPolar : (Vec 4 F → F) →ₗ[F] (Vec 4 F → Vec 4 F → F) where
  toFun q x y := q (x + y) - q x - q y
  map_add' q r := by funext x y; simp only [Pi.add_apply]; ring
  map_smul' c q := by funext x y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem quadPolar_apply (q : Vec 4 F → F) (x y : Vec 4 F) :
    quadPolar q x y = q (x + y) - q x - q y := rfl

theorem quadPolar_product (a b : Dual F (Vec 4 F)) :
    quadPolar (fun x => a x * b x) = productPolar a b := by
  funext x y
  simp only [quadPolar_apply, productPolar, map_add]
  ring

theorem two_eq_zero_of_charTwo [CharP F 2] : (2 : F) = 0 := CharP.cast_eq_zero F 2

theorem quadPolar_square [CharP F 2] (s : Dual F (Vec 4 F)) :
    quadPolar (fun x => s x * s x) = 0 := by
  funext x y
  simp only [quadPolar_apply, map_add, Pi.zero_apply]
  linear_combination (s x * s y) * (two_eq_zero_of_charTwo (F := F))

/-- The radical of the polar form of two independent linear forms is their common kernel. -/
theorem productPolar_radical {a b : Dual F (Vec 4 F)} (hab : LinearIndependent F ![a, b])
    {v : Vec 4 F} (h : ∀ w, productPolar a b w v = 0) : a v = 0 ∧ b v = 0 := by
  have hz : b v • a + a v • b = 0 := by
    refine LinearMap.ext fun w => ?_
    have := h w
    simp only [productPolar] at this
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul, smul_eq_mul]
    linear_combination this
  have := (LinearIndependent.pair_iff.mp hab) _ _ hz
  exact ⟨this.2, this.1⟩

/-- The Plücker relation for the polar form of a product, in characteristic two. -/
theorem productPolar_plucker [CharP F 2] (a b : Dual F (Vec 4 F)) (v₁ v₂ v₃ v₄ : Vec 4 F) :
    productPolar a b v₁ v₂ * productPolar a b v₃ v₄ +
      productPolar a b v₁ v₃ * productPolar a b v₂ v₄ +
      productPolar a b v₁ v₄ * productPolar a b v₂ v₃ = 0 := by
  simp only [productPolar]
  linear_combination (a v₁ * a v₂ * b v₃ * b v₄ + a v₁ * a v₃ * b v₂ * b v₄ +
    a v₁ * a v₄ * b v₂ * b v₃ + a v₂ * a v₃ * b v₁ * b v₄ + a v₂ * a v₄ * b v₁ * b v₃ +
    a v₃ * a v₄ * b v₁ * b v₂) * (two_eq_zero_of_charTwo (F := F))

/-- Frobenius independence: squares of independent linear forms are independent functions. -/
theorem squares_linearIndependent [CharP F 2] [IsAlgClosed F] {κ : Type*} [Fintype κ]
    (s : κ → Dual F (Vec 4 F)) (hs : LinearIndependent F s) :
    LinearIndependent F (fun k => fun x : Vec 4 F => s k x * s k x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  choose d hd using fun k => IsAlgClosed.exists_pow_nat_eq (c k) (n := 2) (by norm_num)
  have hzero : ∑ j, d j • s j = 0 := by
    refine LinearMap.ext fun x => ?_
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    have hsq : (∑ j, d j * s j x) ^ 2 = 0 := by
      rw [sum_pow_char]
      rw [← hx]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hd j]
      ring
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hsq
  have := (Fintype.linearIndependent_iff.mp hs) d hzero k
  rw [← hd k, this]
  ring

/-- Four independent linear forms have a dual family of vectors. -/
theorem exists_dual_vectors (f : Fin 4 → Dual F (Vec 4 F)) (hf : LinearIndependent F f) :
    ∃ v : Fin 4 → Vec 4 F, ∀ k m, f k (v m) = if k = m then 1 else 0 := by
  classical
  let L : Vec 4 F →ₗ[F] (Fin 4 → F) := LinearMap.pi f
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hne) inferInstance
    apply hφ
    have hcomb : ∑ k, φ (Pi.single k 1) • f k = 0 := by
      refine LinearMap.ext fun x => ?_
      have hx : φ (L x) = 0 := by
        have : φ (L x) ∈ (LinearMap.range L).map φ :=
          Submodule.mem_map_of_mem (LinearMap.mem_range_self L x)
        rw [hmap] at this
        simpa using this
      have hLx : L x = ∑ k, f k x • (Pi.single k 1 : Fin 4 → F) := by
        funext m
        simp [L, Finset.sum_apply, Pi.single_apply]
      rw [hLx, map_sum] at hx
      simp only [map_smul, smul_eq_mul] at hx
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      rw [← hx]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hφk := (Fintype.linearIndependent_iff.mp hf) _ hcomb
    apply LinearMap.ext
    intro w
    have hw : w = ∑ k, w k • (Pi.single k 1 : Fin 4 → F) := by
      funext m
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [hφk]
  choose v hv using fun m => hsurj (Pi.single m 1)
  refine ⟨v, fun k m => ?_⟩
  have := congrFun (hv m) k
  simp only [L, LinearMap.pi_apply] at this
  rw [this, Pi.single_apply]

/-- Every vector is the combination of a dual family with the coefficients given by the forms. -/
theorem dual_vectors_expansion (f : Fin 4 → Dual F (Vec 4 F)) (v : Fin 4 → Vec 4 F) (hv : ∀ k m, f k (v m) = if k = m then 1 else 0) (x : Vec 4 F) :
    x = ∑ m, f m x • v m := by
  classical
  let L : Vec 4 F →ₗ[F] (Fin 4 → F) := LinearMap.pi f
  have hsurj : Function.Surjective L := by
    intro w
    refine ⟨∑ m, w m • v m, ?_⟩
    funext k
    simp [L, map_sum, hv, Finset.sum_ite_eq]
  have hinj : Function.Injective L := by
    have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)
    exact h.mpr hsurj
  apply hinj
  funext k
  simp [L, map_sum, hv, Finset.sum_ite_eq]

/-- A linear form is determined by its values on a dual family. -/
theorem functional_expansion (f : Fin 4 → Dual F (Vec 4 F)) (v : Fin 4 → Vec 4 F)
    (hv : ∀ k m, f k (v m) = if k = m then 1 else 0) (φ : Dual F (Vec 4 F)) (w : Vec 4 F) :
    φ w = ∑ m, f m w * φ (v m) := by
  conv_lhs => rw [dual_vectors_expansion f v hv w]
  simp [map_sum, map_smul]

namespace WedgeDecomposition

variable {ι : Type*} [Fintype ι] (E : WedgeDecomposition F ι)

/-- The polar form of summand `l`. -/
def P (l : ι) : Vec 4 F → Vec 4 F → F := productPolar (E.a l) (E.b l)

/-- The summand quadric `x ↦ a l x * b l x`. -/
def f (l : ι) : Vec 4 F → F := fun x => E.a l x * E.b l x

theorem f_mem (l : ι) : E.f l ∈ diagonalProductSpan E.a E.b := by
  rw [diagonalProductSpan_eq_span]
  exact Submodule.subset_span ⟨l, rfl⟩

theorem quadPolar_f (l : ι) : quadPolar (E.f l) = E.P l := quadPolar_product _ _

/-- A summand is square when its two factors are proportional. -/
def IsSquare (l : ι) : Prop := ∃ γ : F, E.b l = γ • E.a l

theorem not_isSquare_iff (hc : Fintype.card ι = 9) (l : ι) :
    ¬ E.IsSquare l ↔ LinearIndependent F ![E.a l, E.b l] := by
  rw [LinearIndependent.pair_iff' (E.factors_ne_zero hc l).1]
  constructor
  · intro h c hc'
    exact h ⟨c, hc'.symm⟩
  · rintro h ⟨γ, hγ⟩
    exact h γ hγ.symm

theorem isSquare_P [CharP F 2] {l : ι} (h : E.IsSquare l) : E.P l = 0 := by
  obtain ⟨γ, hγ⟩ := h
  funext x y
  simp only [P, productPolar, hγ, LinearMap.smul_apply, smul_eq_mul, Pi.zero_apply]
  linear_combination (γ * E.a l x * E.a l y) * (two_eq_zero_of_charTwo (F := F))

/-- Squares and independent polar forms together contribute at most three dimensions to the
quadric span. -/
theorem square_polar_card_le [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9) {m r : ℕ}
    (s : Fin m → ι) (n : Fin r → ι) (hsq : ∀ k, E.IsSquare (s k))
    (hs : LinearIndependent F fun k => E.a (s k))
    (hn : LinearIndependent F fun k => E.P (n k)) : m + r ≤ 3 := by
  classical
  let g : Fin m ⊕ Fin r → (Vec 4 F → F) := Sum.elim (fun k => E.f (s k)) (fun k => E.f (n k))
  have hg : LinearIndependent F g := by
    rw [Fintype.linearIndependent_iff]
    intro c hcomb
    have hpol := congrArg quadPolar hcomb
    rw [map_sum, map_zero] at hpol
    simp only [map_smul, Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, quadPolar_f] at hpol
    have hsqP : ∀ k, E.P (s k) = 0 := fun k => E.isSquare_P (hsq k)
    simp only [hsqP, smul_zero, Finset.sum_const_zero, zero_add] at hpol
    have hr := (Fintype.linearIndependent_iff.mp hn) (fun k => c (Sum.inr k)) hpol
    choose γ hγ using hsq
    have hsqli := squares_linearIndependent _ hs
    rw [Fintype.linearIndependent_iff] at hsqli
    have hl := hsqli (fun k => c (Sum.inl k) * γ k) (by
      funext x
      have h2 := congrFun hcomb x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, hr, zero_mul,
        Finset.sum_const_zero, add_zero, f, hγ, LinearMap.smul_apply] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h2]
      apply Finset.sum_congr rfl
      intro k _
      ring)
    intro i
    cases i with
    | inl k =>
      have hγk : γ k ≠ 0 := by
        intro h0
        apply (E.factors_ne_zero hc (s k)).2
        rw [hγ k, h0, zero_smul]
      exact (mul_eq_zero.mp (hl k)).resolve_right hγk
    | inr k => exact hr k
  let g' : Fin m ⊕ Fin r → diagonalProductSpan E.a E.b := fun i =>
    ⟨g i, by cases i with
      | inl k => exact E.f_mem _
      | inr k => exact E.f_mem _⟩
  have hg' : LinearIndependent F g' := LinearIndependent.of_comp (Submodule.subtype _) hg
  have hle := hg'.fintype_card_le_finrank
  rw [E.diagonal_finrank hc, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- When three polar forms are independent, polarization is injective on the quadric span. -/
theorem quadric_eq_zero_of_polar [CharP F 2] [IsAlgClosed F] (hc : Fintype.card ι = 9)
    (n : Fin 3 → ι) (hn : LinearIndependent F fun k => E.P (n k)) (c : ι → F)
    (hP : ∀ x y, ∑ l, c l * E.P l x y = 0) (x : Vec 4 F) :
    ∑ l, c l * (E.a l x * E.b l x) = 0 := by
  classical
  let q : Vec 4 F → F := ∑ l, c l • E.f l
  have hqmem : q ∈ diagonalProductSpan E.a E.b :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (E.f_mem l)
  have hqpol : quadPolar q = 0 := by
    simp only [q, map_sum, map_smul, quadPolar_f]
    funext x y
    simpa [Finset.sum_apply, smul_eq_mul] using hP x y
  have hfn : LinearIndependent F fun k => E.f (n k) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have := congrArg quadPolar hd
    simp only [map_sum, map_smul, quadPolar_f, map_zero] at this
    exact (Fintype.linearIndependent_iff.mp hn) d this
  have hspan : q ∈ Submodule.span F (Set.range fun k => E.f (n k)) := by
    by_contra hnot
    have hli : LinearIndependent F
        (Fin.cons q (fun k => E.f (n k)) : Fin 4 → (Vec 4 F → F)) :=
      linearIndependent_finCons.mpr ⟨hfn, hnot⟩
    let g' : Fin 4 → diagonalProductSpan E.a E.b := fun i =>
      ⟨(Fin.cons q (fun k => E.f (n k)) : Fin 4 → (Vec 4 F → F)) i, by
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using hqmem
        · simpa using E.f_mem (n k)⟩
    have hg' : LinearIndependent F g' := LinearIndependent.of_comp (Submodule.subtype _) hli
    have hle := hg'.fintype_card_le_finrank
    rw [E.diagonal_finrank hc, Fintype.card_fin] at hle
    omega
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hspan
  have hdz : d = 0 := by
    have := congrArg quadPolar hd
    simp only [map_sum, map_smul, quadPolar_f, hqpol] at this
    funext k
    exact (Fintype.linearIndependent_iff.mp hn) d this k
  have hq0 : q = 0 := by rw [← hd, hdz]; simp
  have := congrFun hq0 x
  simpa [q, Finset.sum_apply, smul_eq_mul, f] using this

end WedgeDecomposition

end OctonionRank
