import OctonionRank.LowerBound.SixWiseFlatShiftAlgebra
import OctonionRank.LowerBound.SixWiseFlatNinePencils

/-! The nine-label obstruction, in label
coordinates. Two-dimensional second and third input spaces `Y,Z` are supported on nine labels
`S`, annihilate each other through every first input, and carry a bilinear family `X y z` of
first inputs killed by `y` and by `z`. The argument is carried out with label vectors: the four
product vectors give a nonsingular two-by-two relation, which aligns the two evaluation lines,
and the coefficient identities of the bilinear family feed the shift obstruction. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

theorem exists_pair_basis {W : Submodule F (Vec 8 F)} (hW : finrank F W = 2) :
    ∃ u0 ∈ W, ∃ u1 ∈ W, LinearIndependent F ![u0, u1] ∧
      ∀ w ∈ W, ∃ a b : F, w = a • u0 + b • u1 := by
  let B := Module.finBasisOfFinrankEq F W hW
  refine ⟨(B 0 : Vec 8 F), (B 0).2, (B 1 : Vec 8 F), (B 1).2, ?_, ?_⟩
  · have h := B.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    have he : (W.subtype ∘ B) = ![(B 0 : Vec 8 F), (B 1 : Vec 8 F)] := by
      funext i
      fin_cases i <;> rfl
    rwa [he] at h
  · intro w hw
    refine ⟨B.repr ⟨w, hw⟩ 0, B.repr ⟨w, hw⟩ 1, ?_⟩
    have h := B.sum_repr ⟨w, hw⟩
    rw [Fin.sum_univ_two] at h
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_add, Submodule.coe_smul] at h'
    exact h'.symm

theorem pair_ne_zero_of_independent {u0 u1 : Vec 8 F} (h : LinearIndependent F ![u0, u1])
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : a • u0 + b • u1 ≠ 0 := by
  intro h0
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp h a b h0
  rcases hab with h | h
  · exact h ha
  · exact h hb

theorem dot_add_right' (a x y : Vec 8 F) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem exists_good_pair_basis [Infinite F] {r : ℕ} (v : Fin r → Vec 8 F) (S : Finset (Fin r))
    {W : Submodule F (Vec 8 F)} (hW : finrank F W = 2)
    (hfull : ∀ t ∈ S, ∃ w ∈ W, dot (v t) w ≠ 0) :
    ∃ y0 ∈ W, ∃ y1 ∈ W, LinearIndependent F ![y0, y1] ∧
      (∀ w ∈ W, ∃ a b : F, w = a • y0 + b • y1) ∧ ∀ t ∈ S, dot (v t) y0 ≠ 0 := by
  classical
  obtain ⟨u0, hu0, u1, hu1, hind, hspan⟩ := exists_pair_basis hW
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (S.image fun t => -(dot (v t) u0) / dot (v t) u1)
  refine ⟨u0 + s • u1, W.add_mem hu0 (W.smul_mem s hu1), u1, hu1, ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    have h : a • u0 + (a * s + b) • u1 = 0 := by
      rw [← hab, smul_add, smul_smul, add_smul, add_assoc]
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp hind _ _ h
    exact ⟨ha, by rw [ha, zero_mul, zero_add] at hb; exact hb⟩
  · intro w hw
    obtain ⟨a, b, rfl⟩ := hspan w hw
    refine ⟨a, b - a * s, ?_⟩
    rw [smul_add, smul_smul, sub_smul, mul_smul]
    abel
  · intro t ht h0
    rw [dot_add_right', dot_smul_right'] at h0
    by_cases h1 : dot (v t) u1 = 0
    · rw [h1, mul_zero, add_zero] at h0
      obtain ⟨w, hw, hwt⟩ := hfull t ht
      obtain ⟨a, b, rfl⟩ := hspan w hw
      apply hwt
      rw [dot_add_right', dot_smul_right', dot_smul_right', h0, h1, mul_zero, mul_zero, add_zero]
    · apply hs
      refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
      field_simp
      linear_combination -h0

theorem vec_eq_zero_of_dot {u : Vec 8 F} (h : ∀ x, dot u x = 0) : u = 0 := by
  funext i
  have := h (Pi.single i 1)
  simpa [dot, Pi.single_apply] using this

theorem dot_sum_smul {r : ℕ} (l : Fin r → F) (v : Fin r → Vec 8 F) (x : Vec 8 F) :
    dot (∑ t, l t • v t) x = ∑ t, l t * dot (v t) x := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

/-- A relation supported on at most six labels of a six-wise independent family is trivial. -/
theorem relation_zero_of_small_support (v : Fin 18 → Vec 8 F)
    (hv : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) v I) = 6)
    (C : Finset (Fin 18)) (hC : C.card ≤ 6) (l : Fin 18 → F) (hl : ∀ t ∉ C, l t = 0)
    (h : ∑ t, l t • v t = 0) : ∀ t, l t = 0 := by
  classical
  intro t
  by_cases ht : t ∈ C
  · have hrk := finrank_labelSpan_eq_card v hv hC
    have h' : ∑ t ∈ C, l t • v t = 0 := by
      rw [← h]
      exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by rw [hl s hs, zero_smul]
    exact labelSpan_relation_zero v C hrk l h' t ht
  · exact hl t ht

/-- Label vectors supported on `S` whose `w`-rescaling is a relation of `v`. -/
def labelRelations (v : Fin 18 → Vec 8 F) (w : Fin 18 → F) (S : Finset (Fin 18)) :
    Submodule F (Fin 18 → F) where
  carrier := {l | (∀ t ∉ S, l t = 0) ∧ ∑ t, (l t * w t) • v t = 0}
  add_mem' := by
    rintro l l' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun t ht => by simp [h1 t ht, h1' t ht], ?_⟩
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib, h2, h2', add_zero]
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro c l ⟨h1, h2⟩
    refine ⟨fun t ht => by simp [h1 t ht], ?_⟩
    have e : ∑ t, ((c • l) t * w t) • v t = c • ∑ t, (l t * w t) • v t := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_assoc]
    rw [e, h2, smul_zero]

theorem mem_labelRelations (v : Fin 18 → Vec 8 F) (w : Fin 18 → F) (S : Finset (Fin 18))
    (l : Fin 18 → F) :
    l ∈ labelRelations v w S ↔ (∀ t ∉ S, l t = 0) ∧ ∑ t, (l t * w t) • v t = 0 := Iff.rfl

theorem finrank_labelRelations_le_three (v : Fin 18 → Vec 8 F)
    (hv : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) v I) = 6)
    (w : Fin 18 → F) (S : Finset (Fin 18)) (hS : S.card = 9) (hw : ∀ t ∈ S, w t ≠ 0) :
    finrank F (labelRelations v w S) ≤ 3 := by
  classical
  obtain ⟨u1, u2, u3, h1, h2, h3, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  let L : labelRelations v w S →ₗ[F] (Fin 3 → F) :=
    { toFun := fun l => ![(l : Fin 18 → F) u1, (l : Fin 18 → F) u2, (l : Fin 18 → F) u3]
      map_add' := fun l l' => by funext i; fin_cases i <;> rfl
      map_smul' := fun c l => by funext i; fin_cases i <;> rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨l, hl1, hl2⟩ hl
    have hz : ![l u1, l u2, l u3] = 0 := hl
    have hu1 : l u1 = 0 := congrFun hz 0
    have hu2 : l u2 = 0 := congrFun hz 1
    have hu3 : l u3 = 0 := congrFun hz 2
    let C := ((S.erase u1).erase u2).erase u3
    have hC : C.card = 6 := by
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem h1, hS]
      · exact Finset.mem_erase.mpr ⟨h12.symm, h2⟩
      · exact Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
    have hzero := relation_zero_of_small_support v hv C (by omega) (fun t => l t * w t)
      (fun t ht => by
        by_cases htS : t ∈ S
        · have : t = u1 ∨ t = u2 ∨ t = u3 := by
            by_contra! hne
            exact ht (Finset.mem_erase.mpr ⟨hne.2.2, Finset.mem_erase.mpr ⟨hne.2.1,
              Finset.mem_erase.mpr ⟨hne.1, htS⟩⟩⟩)
          rcases this with rfl | rfl | rfl
          · rw [hu1, zero_mul]
          · rw [hu2, zero_mul]
          · rw [hu3, zero_mul]
        · rw [hl1 t htS, zero_mul]) hl2
    apply Subtype.ext
    funext t
    by_cases htS : t ∈ S
    · exact (mul_eq_zero.mp (hzero t)).resolve_right (hw t htS)
    · exact hl1 t htS
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

/-- A singular nonzero two-by-two matrix is an outer product. -/
theorem rank_one_of_det_zero {m00 m01 m10 m11 : F} (hdet : m00 * m11 - m01 * m10 = 0)
    (hne : m00 ≠ 0 ∨ m01 ≠ 0 ∨ m10 ≠ 0 ∨ m11 ≠ 0) :
    ∃ u0 u1 v0 v1 : F, (u0 ≠ 0 ∨ u1 ≠ 0) ∧ (v0 ≠ 0 ∨ v1 ≠ 0) ∧
      m00 = u0 * v0 ∧ m01 = u0 * v1 ∧ m10 = u1 * v0 ∧ m11 = u1 * v1 := by
  by_cases h00 : m00 = 0
  · by_cases h01 : m01 = 0
    · refine ⟨0, 1, m10, m11, Or.inr one_ne_zero, ?_, by simp [h00], by simp [h01], by simp,
        by simp⟩
      rcases hne with h | h | h | h
      · exact absurd h00 h
      · exact absurd h01 h
      · exact Or.inl h
      · exact Or.inr h
    · have h10 : m10 = 0 := by
        have : m01 * m10 = 0 := by linear_combination -hdet + m11 * h00
        exact (mul_eq_zero.mp this).resolve_left h01
      refine ⟨1, m11 / m01, m00, m01, Or.inl one_ne_zero, Or.inr h01, by ring, by ring, ?_, ?_⟩
      · rw [h00, h10, mul_zero]
      · field_simp
  · refine ⟨1, m10 / m00, m00, m01, Or.inl one_ne_zero, Or.inl h00, by ring, by ring, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination hdet

theorem zorn_eq_sum_smul {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (x y : Vec 8 F) : zorn x y = ∑ t, (dot (d.a t) x * dot (d.b t) y) • d.c t := by
  rw [← eval_zornTensor, d.eval_eq]
  funext o
  simp [Finset.sum_apply]

/-- A first input killed by `y` gives a relation of the third coefficients. -/
theorem third_relation_of_mul_zero (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (h : zorn x y = 0) :
    ∑ t, (dot (d.a t) x * dot (d.b t) y) • d.c t = 0 := by
  rw [← zorn_eq_sum_smul, h]

/-- A first input killed by `z` through every second input gives a relation of the second
coefficients. -/
theorem second_relation_of_output_zero (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x z : Vec 8 F} (h : ∀ w, dot (zorn x w) z = 0) :
    ∑ t, (dot (d.a t) x * dot (d.c t) z) • d.b t = 0 := by
  apply vec_eq_zero_of_dot
  intro w
  rw [dot_sum_smul, ← h w, zorn_dot_expand d]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- Second and third inputs annihilating each other through every first input give a relation
of the first coefficients. -/
theorem first_relation_of_pair_zero (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {y z : Vec 8 F} (h : ∀ x, dot (zorn x y) z = 0) :
    ∑ t, (dot (d.b t) y * dot (d.c t) z) • d.a t = 0 := by
  apply vec_eq_zero_of_dot
  intro x
  rw [dot_sum_smul, ← h x, zorn_dot_expand d]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem polarize_relation (v : Fin 18 → Vec 8 F) (f f' g g' : Fin 18 → F)
    (h1 : ∑ t, (f t * g t) • v t = 0) (h2 : ∑ t, (f' t * g' t) • v t = 0)
    (h3 : ∑ t, ((f t + f' t) * (g t + g' t)) • v t = 0) :
    ∑ t, (f t * g' t + f' t * g t) • v t = 0 := by
  have e : ∀ t, ((f t + f' t) * (g t + g' t)) • v t =
      (f t * g t) • v t + (f' t * g' t) • v t + (f t * g' t + f' t * g t) • v t := by
    intro t
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  simp only [e, Finset.sum_add_distrib, h1, h2, zero_add] at h3
  exact h3

/-- Four product vectors on nine labels satisfy a nontrivial bilinear relation. -/
theorem zorn_nine_label_relation (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) d.a I) = 6)
    (S : Finset (Fin 18)) (hS : S.card = 9) (y0 y1 z0 z1 : Vec 8 F)
    (hy0 : ∀ t ∉ S, dot (d.b t) y0 = 0) (hy1 : ∀ t ∉ S, dot (d.b t) y1 = 0)
    (h00 : ∀ x, dot (zorn x y0) z0 = 0) (h01 : ∀ x, dot (zorn x y0) z1 = 0)
    (h10 : ∀ x, dot (zorn x y1) z0 = 0) (h11 : ∀ x, dot (zorn x y1) z1 = 0) :
    ∃ m00 m01 m10 m11 : F, (m00 ≠ 0 ∨ m01 ≠ 0 ∨ m10 ≠ 0 ∨ m11 ≠ 0) ∧
      ∀ t, m00 * dot (d.b t) y0 * dot (d.c t) z0 + m01 * dot (d.b t) y0 * dot (d.c t) z1 +
        m10 * dot (d.b t) y1 * dot (d.c t) z0 + m11 * dot (d.b t) y1 * dot (d.c t) z1 = 0 := by
  classical
  obtain ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  let π : Fin 4 → Fin 18 → F := ![fun t => dot (d.b t) y0 * dot (d.c t) z0,
    fun t => dot (d.b t) y0 * dot (d.c t) z1, fun t => dot (d.b t) y1 * dot (d.c t) z0,
    fun t => dot (d.b t) y1 * dot (d.c t) z1]
  let u : Fin 3 → Fin 18 := ![u1, u2, u3]
  let M : Matrix (Fin 3) (Fin 4) F := fun i j => π j (u i)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hMc : M.mulVec c = 0 := hc
  let l : Fin 18 → F := fun t => c 0 * π 0 t + c 1 * π 1 t + c 2 * π 2 t + c 3 * π 3 t
  have hlrel : ∑ t, l t • d.a t = 0 := by
    have r0 := first_relation_of_pair_zero d h00
    have r1 := first_relation_of_pair_zero d h01
    have r2 := first_relation_of_pair_zero d h10
    have r3 := first_relation_of_pair_zero d h11
    have e : ∀ t, l t • d.a t = c 0 • ((dot (d.b t) y0 * dot (d.c t) z0) • d.a t) +
        c 1 • ((dot (d.b t) y0 * dot (d.c t) z1) • d.a t) +
        c 2 • ((dot (d.b t) y1 * dot (d.c t) z0) • d.a t) +
        c 3 • ((dot (d.b t) y1 * dot (d.c t) z1) • d.a t) := by
      intro t
      simp only [l, π, smul_smul, ← add_smul]
      rfl
    simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, r0, r1, r2, r3, smul_zero,
      add_zero]
  let C := ((S.erase u1).erase u2).erase u3
  have hC : C.card = 6 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hu1, hS]
    · exact Finset.mem_erase.mpr ⟨h12.symm, hu2⟩
    · exact Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hu3⟩⟩
  have hlu (i : Fin 3) : l (u i) = 0 := by
    have h := congrFun hMc i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, M] at h
    simp only [l]
    linear_combination h
  have hlz := relation_zero_of_small_support d.a hA C (by omega) l (fun t ht => by
    by_cases htS : t ∈ S
    · have : t = u1 ∨ t = u2 ∨ t = u3 := by
        by_contra! hne
        exact ht (Finset.mem_erase.mpr ⟨hne.2.2, Finset.mem_erase.mpr ⟨hne.2.1,
          Finset.mem_erase.mpr ⟨hne.1, htS⟩⟩⟩)
      rcases this with rfl | rfl | rfl
      · exact hlu 0
      · exact hlu 1
      · exact hlu 2
    · simp only [l, π]
      simp [hy0 t htS, hy1 t htS]) hlrel
  refine ⟨c 0, c 1, c 2, c 3, ?_, fun t => ?_⟩
  · by_contra! h
    apply hc0
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · have h := hlz t
    simp only [l, π, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two] at h
    linear_combination h

theorem activeVectorLabels_subset_of_supp {r : ℕ} (v : Fin r → Vec 8 F) (S : Finset (Fin r))
    {y : Vec 8 F} (h : ∀ t ∉ S, dot (v t) y = 0) : activeVectorLabels v y ⊆ S := by
  intro t ht
  by_contra hn
  exact (mem_activeVectorLabels v y t).mp ht (h t hn)

/-- The bilinear relation of the four product vectors is nonsingular. -/
theorem zorn_nine_label_det (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (S : Finset (Fin 18)) (hS : S.card = 9) {Y Z : Submodule F (Vec 8 F)}
    (hYsupp : ∀ y ∈ Y, ∀ t ∉ S, dot (d.b t) y = 0) (hZsupp : ∀ z ∈ Z, ∀ t ∉ S, dot (d.c t) z = 0)
    (hNoPair : ∀ y ∈ Y, ∀ z ∈ Z, y ≠ 0 → z ≠ 0 → (activeVectorLabels d.b y).card ≤ 7 →
      (activeVectorLabels d.c z).card ≤ 7 → False)
    {y0 y1 z0 z1 : Vec 8 F} (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hz0 : z0 ∈ Z) (hz1 : z1 ∈ Z)
    (hyind : LinearIndependent F ![y0, y1]) (hzind : LinearIndependent F ![z0, z1])
    {m00 m01 m10 m11 : F} (hmne : m00 ≠ 0 ∨ m01 ≠ 0 ∨ m10 ≠ 0 ∨ m11 ≠ 0)
    (hm : ∀ t, m00 * dot (d.b t) y0 * dot (d.c t) z0 + m01 * dot (d.b t) y0 * dot (d.c t) z1 +
        m10 * dot (d.b t) y1 * dot (d.c t) z0 + m11 * dot (d.b t) y1 * dot (d.c t) z1 = 0) :
    m00 * m11 - m01 * m10 ≠ 0 := by
  classical
  intro hdet
  obtain ⟨u0, u1, v0, v1, hu, hv, e00, e01, e10, e11⟩ := rank_one_of_det_zero hdet hmne
  let y := u0 • y0 + u1 • y1
  let z := v0 • z0 + v1 • z1
  have hy : y ∈ Y := Y.add_mem (Y.smul_mem _ hy0) (Y.smul_mem _ hy1)
  have hz : z ∈ Z := Z.add_mem (Z.smul_mem _ hz0) (Z.smul_mem _ hz1)
  have hyn : y ≠ 0 := pair_ne_zero_of_independent hyind hu
  have hzn : z ≠ 0 := pair_ne_zero_of_independent hzind hv
  have hprod (t : Fin 18) : dot (d.b t) y * dot (d.c t) z = 0 := by
    simp only [y, z, dot_add_right', dot_smul_right']
    have h := hm t
    rw [e00, e01, e10, e11] at h
    linear_combination h
  have hdis : Disjoint (activeVectorLabels d.b y) (activeVectorLabels d.c z) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact mul_ne_zero ((mem_activeVectorLabels _ _ _).mp h1) ((mem_activeVectorLabels _ _ _).mp h2)
      (hprod t)
  have hsub : activeVectorLabels d.b y ∪ activeVectorLabels d.c z ⊆ S :=
    Finset.union_subset (activeVectorLabels_subset_of_supp d.b S (hYsupp y hy))
      (activeVectorLabels_subset_of_supp d.c S (hZsupp z hz))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hS] at hc
  have h4y := zorn_second_active_card_lower d hyn
  have h4z := zorn_third_active_card_lower d hzn
  exact hNoPair y hy z hz hyn hzn (by omega) (by omega)

/-- The nine-label obstruction. -/
theorem zorn_nine_label_configuration_impossible [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (hS6 : ZornSixWise d)
    (S : Finset (Fin 18)) (hS : S.card = 9)
    (hRA : finrank F (labelSpan (F := F) d.a S) = 6)
    (Y Z : Submodule F (Vec 8 F)) (hY : finrank F Y = 2) (hZ : finrank F Z = 2)
    (hYsupp : ∀ y ∈ Y, ∀ t ∉ S, dot (d.b t) y = 0) (hZsupp : ∀ z ∈ Z, ∀ t ∉ S, dot (d.c t) z = 0)
    (hYfull : ∀ t ∈ S, ∃ y ∈ Y, dot (d.b t) y ≠ 0) (hZfull : ∀ t ∈ S, ∃ z ∈ Z, dot (d.c t) z ≠ 0)
    (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, ∀ x, dot (zorn x y) z = 0)
    (hNoPair : ∀ y ∈ Y, ∀ z ∈ Z, y ≠ 0 → z ≠ 0 → (activeVectorLabels d.b y).card ≤ 7 →
      (activeVectorLabels d.c z).card ≤ 7 → False)
    (X : Vec 8 F →ₗ[F] Vec 8 F →ₗ[F] Vec 8 F)
    (hX1 : ∀ y ∈ Y, ∀ z ∈ Z, zorn (X y z) y = 0)
    (hX2 : ∀ y ∈ Y, ∀ z ∈ Z, ∀ w, dot (zorn (X y z) w) z = 0)
    (hXind : ∀ y0 ∈ Y, ∀ y1 ∈ Y, ∀ z0 ∈ Z, ∀ z1 ∈ Z, LinearIndependent F ![y0, y1] →
      LinearIndependent F ![z0, z1] → ∀ c00 c01 c10 c11 : F,
      (∀ t ∈ S, dot (d.a t) (c00 • X y0 z0 + c01 • X y0 z1 + c10 • X y1 z0 + c11 • X y1 z1) = 0) →
      c00 = 0 ∧ c01 = 0 ∧ c10 = 0 ∧ c11 = 0) : False := by
  classical
  have hSixA := fun I hI => (hS6 I hI).1
  have hSixB := fun I hI => (hS6 I hI).2.1
  have hSixC := fun I hI => (hS6 I hI).2.2
  -- bases
  obtain ⟨y0, hy0, y1, hy1, hyind, hyspan, hB0S⟩ := exists_good_pair_basis d.b S hY hYfull
  obtain ⟨z0, hz0, z1, hz1, hzind, hzspan⟩ := exists_pair_basis hZ
  obtain ⟨m00, m01, m10, m11, hmne, hm⟩ := zorn_nine_label_relation d hSixA S hS y0 y1 z0 z1
    (hYsupp y0 hy0) (hYsupp y1 hy1) (hYZ y0 hy0 z0 hz0) (hYZ y0 hy0 z1 hz1)
    (hYZ y1 hy1 z0 hz0) (hYZ y1 hy1 z1 hz1)
  have hdet := zorn_nine_label_det d S hS hYsupp hZsupp hNoPair hy0 hy1 hz0 hz1 hyind hzind
    hmne hm
  set δ := m00 * m11 - m01 * m10 with hδ
  -- aligned basis of Z
  let z'0 := (-δ⁻¹) • (m10 • z0 + m11 • z1)
  let z'1 := δ⁻¹ • (m00 • z0 + m01 • z1)
  have hz'0 : z'0 ∈ Z := Z.smul_mem _ (Z.add_mem (Z.smul_mem _ hz0) (Z.smul_mem _ hz1))
  have hz'1 : z'1 ∈ Z := Z.smul_mem _ (Z.add_mem (Z.smul_mem _ hz0) (Z.smul_mem _ hz1))
  have hz'ind : LinearIndependent F ![z'0, z'1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e : a • z'0 + b • z'1 = (a * -δ⁻¹ * m10 + b * δ⁻¹ * m00) • z0 +
        (a * -δ⁻¹ * m11 + b * δ⁻¹ * m01) • z1 := by
      simp only [z'0, z'1, smul_add, smul_smul]
      module
    rw [e] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hzind _ _ hab
    have hδ0 : δ⁻¹ ≠ 0 := inv_ne_zero hdet
    have g1 : -a * m10 + b * m00 = 0 := by
      have : δ⁻¹ * (-a * m10 + b * m00) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left hδ0
    have g2 : -a * m11 + b * m01 = 0 := by
      have : δ⁻¹ * (-a * m11 + b * m01) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left hδ0
    constructor
    · have : a * δ = 0 := by rw [hδ]; linear_combination m01 * g1 - m00 * g2
      exact (mul_eq_zero.mp this).resolve_right hdet
    · have : b * δ = 0 := by rw [hδ]; linear_combination m11 * g1 - m10 * g2
      exact (mul_eq_zero.mp this).resolve_right hdet
  -- evaluations
  have hC0 (t : Fin 18) : dot (d.c t) z'0 =
      -δ⁻¹ * (m10 * dot (d.c t) z0 + m11 * dot (d.c t) z1) := by
    simp only [z'0, dot_smul_right', dot_add_right']
  have hC1 (t : Fin 18) : dot (d.c t) z'1 =
      δ⁻¹ * (m00 * dot (d.c t) z0 + m01 * dot (d.c t) z1) := by
    simp only [z'1, dot_smul_right', dot_add_right']
  have hstar (t : Fin 18) : dot (d.c t) z'1 * dot (d.b t) y0 =
      dot (d.c t) z'0 * dot (d.b t) y1 := by
    rw [hC0, hC1]
    linear_combination δ⁻¹ * hm t
  have hG0 (t : Fin 18) : dot (d.c t) z0 = m01 * dot (d.c t) z'0 + m11 * dot (d.c t) z'1 := by
    rw [hC0, hC1]
    field_simp
    rw [hδ]
    ring
  have hG1 (t : Fin 18) : dot (d.c t) z1 = -(m00 * dot (d.c t) z'0 + m10 * dot (d.c t) z'1) := by
    rw [hC0, hC1]
    field_simp
    rw [hδ]
    ring
  have hC0S (t : Fin 18) (ht : t ∈ S) : dot (d.c t) z'0 ≠ 0 := by
    intro h0
    have h1 : dot (d.c t) z'1 = 0 := by
      have := hstar t
      rw [h0, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_right (hB0S t ht)
    obtain ⟨z, hz, hzt⟩ := hZfull t ht
    obtain ⟨a, b, rfl⟩ := hzspan z hz
    apply hzt
    rw [dot_add_right', dot_smul_right', dot_smul_right', hG0, hG1, h0, h1]
    ring
  -- the shift and the scale
  let B0 : Fin 18 → F := fun t => dot (d.b t) y0
  let B1 : Fin 18 → F := fun t => dot (d.b t) y1
  let C0 : Fin 18 → F := fun t => dot (d.c t) z'0
  let C1 : Fin 18 → F := fun t => dot (d.c t) z'1
  let τ : Fin 18 → F := fun t => B1 t / B0 t
  let σ : Fin 18 → F := fun t => C0 t / B0 t
  have hB0off (t : Fin 18) (ht : t ∉ S) : B0 t = 0 := hYsupp y0 hy0 t ht
  have hB1off (t : Fin 18) (ht : t ∉ S) : B1 t = 0 := hYsupp y1 hy1 t ht
  have hC0off (t : Fin 18) (ht : t ∉ S) : C0 t = 0 := hZsupp z'0 hz'0 t ht
  have hC1off (t : Fin 18) (ht : t ∉ S) : C1 t = 0 := hZsupp z'1 hz'1 t ht
  have hτB (t : Fin 18) : B1 t = τ t * B0 t := by
    by_cases ht : t ∈ S
    · have h0 : B0 t ≠ 0 := hB0S t ht
      simp only [τ]
      field_simp
    · simp only [τ, hB0off t ht, hB1off t ht, mul_zero]
  have hσ0 (t : Fin 18) : C0 t = σ t * B0 t := by
    by_cases ht : t ∈ S
    · have h0 : B0 t ≠ 0 := hB0S t ht
      simp only [σ]
      field_simp
    · simp only [σ, hB0off t ht, hC0off t ht, mul_zero]
  have hσ1 (t : Fin 18) : C1 t = σ t * (τ t * B0 t) := by
    by_cases ht : t ∈ S
    · have hb := hB0S t ht
      have h := hstar t
      change C1 t * B0 t = C0 t * B1 t at h
      rw [hσ0 t, hτB t] at h
      have : (C1 t - σ t * (τ t * B0 t)) * B0 t = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
    · simp only [hB0off t ht, hC1off t ht, mul_zero]
  have hσS (t : Fin 18) (ht : t ∈ S) : σ t ≠ 0 := by
    intro h
    exact hC0S t ht (by have := hσ0 t; rw [h, zero_mul] at this; exact this)
  -- distinct shifts
  have hτinj : Set.InjOn τ S := by
    intro t ht t' ht' htt
    by_contra hne
    have hb := hB0S t ht
    let ys := B1 t • y0 + (-B0 t) • y1
    let zs := C1 t • z'0 + (-C0 t) • z'1
    have hys : ys ∈ Y := Y.add_mem (Y.smul_mem _ hy0) (Y.smul_mem _ hy1)
    have hzs : zs ∈ Z := Z.add_mem (Z.smul_mem _ hz'0) (Z.smul_mem _ hz'1)
    have hysn : ys ≠ 0 := pair_ne_zero_of_independent hyind (Or.inr (neg_ne_zero.mpr hb))
    have hzsn : zs ≠ 0 :=
      pair_ne_zero_of_independent hz'ind (Or.inr (neg_ne_zero.mpr (hC0S t ht)))
    have hyv (s : Fin 18) : dot (d.b s) ys = B1 t * B0 s - B0 t * B1 s := by
      simp only [ys, dot_add_right', dot_smul_right', B0, B1]
      ring
    have hzv (s : Fin 18) : dot (d.c s) zs = C1 t * C0 s - C0 t * C1 s := by
      simp only [zs, dot_add_right', dot_smul_right', C0, C1]
      ring
    have hτt : τ t' = τ t := htt.symm
    have hy_sub : activeVectorLabels d.b ys ⊆ (S.erase t).erase t' := by
      intro s hs
      have hs' := (mem_activeVectorLabels _ _ _).mp hs
      rw [hyv] at hs'
      have hsS : s ∈ S := by
        by_contra h
        exact hs' (by rw [hB0off s h, hB1off s h]; ring)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsS⟩⟩
      · intro hst
        rw [hst] at hs'
        exact hs' (by rw [hτB t', hτB t, hτt]; ring)
      · intro hst
        rw [hst] at hs'
        exact hs' (by ring)
    have hz_sub : activeVectorLabels d.c zs ⊆ (S.erase t).erase t' := by
      intro s hs
      have hs' := (mem_activeVectorLabels _ _ _).mp hs
      rw [hzv] at hs'
      have hsS : s ∈ S := by
        by_contra h
        exact hs' (by rw [hC0off s h, hC1off s h]; ring)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsS⟩⟩
      · intro hst
        rw [hst] at hs'
        exact hs' (by rw [hσ1 t', hσ1 t, hσ0 t', hσ0 t, hτt]; ring)
      · intro hst
        rw [hst] at hs'
        exact hs' (by ring)
    have hcard : ((S.erase t).erase t').card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hne h.symm, ht'⟩),
        Finset.card_erase_of_mem ht, hS]
    exact hNoPair ys hys zs hzs hysn hzsn
      (by have := Finset.card_le_card hy_sub; omega)
      (by have := Finset.card_le_card hz_sub; omega)
  -- the bilinear family in the new bases
  let A : Vec 8 F → Fin 18 → F := fun x t => dot (d.a t) x
  have hM1 (y z : Vec 8 F) (hy : y ∈ Y) (hz : z ∈ Z) :
      ∑ t, (A (X y z) t * dot (d.b t) y) • d.c t = 0 :=
    third_relation_of_mul_zero d (hX1 y hy z hz)
  have hM2 (y z : Vec 8 F) (hy : y ∈ Y) (hz : z ∈ Z) :
      ∑ t, (A (X y z) t * dot (d.c t) z) • d.b t = 0 :=
    second_relation_of_output_zero d (hX2 y hy z hz)
  have hAadd (x x' : Vec 8 F) (t : Fin 18) : A (x + x') t = A x t + A x' t := dot_add_right' _ _ _
  -- polarized identities
  have hM2pol (y : Vec 8 F) (hy : y ∈ Y) :
      ∑ t, (A (X y z'0) t * C1 t + A (X y z'1) t * C0 t) • d.b t = 0 := by
    apply polarize_relation d.b _ _ _ _ (hM2 y z'0 hy hz'0) (hM2 y z'1 hy hz'1)
    have h := hM2 y (z'0 + z'1) hy (Z.add_mem hz'0 hz'1)
    simp only [map_add, hAadd, dot_add_right'] at h
    exact h
  have hM1pol (z : Vec 8 F) (hz : z ∈ Z) :
      ∑ t, (A (X y0 z) t * B1 t + A (X y1 z) t * B0 t) • d.c t = 0 := by
    apply polarize_relation d.c _ _ _ _ (hM1 y0 z hy0 hz) (hM1 y1 z hy1 hz)
    have h := hM1 (y0 + y1) z (Y.add_mem hy0 hy1) hz
    simp only [map_add, LinearMap.add_apply, hAadd, dot_add_right'] at h
    exact h
  -- the label vectors
  let φ : Vec 8 F → Fin 18 → F := fun x t => σ t * A x t * B0 t
  let σinv : Fin 18 → F := fun t => (σ t)⁻¹
  let Bs := labelRelations d.b (fun _ => 1) S
  let Cs := labelRelations d.c σinv S
  have hφoff (x : Vec 8 F) (t : Fin 18) (ht : t ∉ S) : φ x t = 0 := by
    simp only [φ, hB0off t ht, mul_zero]
  have hBs (l : Fin 18 → F) (hl : ∀ t ∉ S, l t = 0) (μ : Fin 18 → F)
      (hlμ : ∀ t, l t = μ t) (hμ : ∑ t, μ t • d.b t = 0) : l ∈ Bs := by
    refine ⟨hl, ?_⟩
    simp only [mul_one, hlμ]
    exact hμ
  have hCs (l : Fin 18 → F) (hl : ∀ t ∉ S, l t = 0) (μ : Fin 18 → F)
      (hlμ : ∀ t ∈ S, l t = σ t * μ t) (hμ : ∑ t, μ t • d.c t = 0)
      (hμoff : ∀ t ∉ S, μ t = 0) : l ∈ Cs := by
    refine ⟨hl, ?_⟩
    have e : ∀ t, l t * σinv t = μ t := by
      intro t
      by_cases ht : t ∈ S
      · rw [hlμ t ht]
        simp only [σinv]
        field_simp [hσS t ht]
      · rw [hl t ht, hμoff t ht, zero_mul]
    simp only [e]
    exact hμ
  have hτφ (x : Vec 8 F) (t : Fin 18) : (τ * φ x) t = σ t * A x t * B1 t := by
    simp only [Pi.mul_apply, φ, hτB t]
    ring
  -- memberships in Bs
  have hB1 : φ (X y0 z'0) ∈ Bs := hBs _ (hφoff _) _ (fun t => by
      show φ (X y0 z'0) t = A (X y0 z'0) t * C0 t
      simp only [φ]; rw [hσ0 t]; ring) (hM2 y0 z'0 hy0 hz'0)
  have hB2 : φ (X y1 z'0) ∈ Bs := hBs _ (hφoff _) _ (fun t => by
      show φ (X y1 z'0) t = A (X y1 z'0) t * C0 t
      simp only [φ]; rw [hσ0 t]; ring) (hM2 y1 z'0 hy1 hz'0)
  have hB3 : τ * φ (X y0 z'1) ∈ Bs := hBs _ (fun t ht => by rw [hτφ, hB1off t ht, mul_zero]) _
    (fun t => by
      show (τ * φ (X y0 z'1)) t = A (X y0 z'1) t * C1 t
      rw [hτφ, hτB t, hσ1 t]; ring) (hM2 y0 z'1 hy0 hz'1)
  have hB4 : τ * φ (X y1 z'1) ∈ Bs := hBs _ (fun t ht => by rw [hτφ, hB1off t ht, mul_zero]) _
    (fun t => by
      show (τ * φ (X y1 z'1)) t = A (X y1 z'1) t * C1 t
      rw [hτφ, hτB t, hσ1 t]; ring) (hM2 y1 z'1 hy1 hz'1)
  have hB5 : τ * φ (X y0 z'0) + φ (X y0 z'1) ∈ Bs := hBs _
    (fun t ht => by rw [Pi.add_apply, hτφ, hφoff _ t ht, hB1off t ht]; ring) _
    (fun t => by
      show (τ * φ (X y0 z'0) + φ (X y0 z'1)) t =
        A (X y0 z'0) t * C1 t + A (X y0 z'1) t * C0 t
      rw [Pi.add_apply, hτφ]; simp only [φ]; rw [hσ1 t, hσ0 t, hτB t]; ring)
    (hM2pol y0 hy0)
  have hB6 : τ * φ (X y1 z'0) + φ (X y1 z'1) ∈ Bs := hBs _
    (fun t ht => by rw [Pi.add_apply, hτφ, hφoff _ t ht, hB1off t ht]; ring) _
    (fun t => by
      show (τ * φ (X y1 z'0) + φ (X y1 z'1)) t =
        A (X y1 z'0) t * C1 t + A (X y1 z'1) t * C0 t
      rw [Pi.add_apply, hτφ]; simp only [φ]; rw [hσ1 t, hσ0 t, hτB t]; ring)
    (hM2pol y1 hy1)
  -- memberships in Cs
  have hAB0off (x : Vec 8 F) (t : Fin 18) (ht : t ∉ S) : A x t * B0 t = 0 := by
    rw [hB0off t ht, mul_zero]
  have hAB1off (x : Vec 8 F) (t : Fin 18) (ht : t ∉ S) : A x t * B1 t = 0 := by
    rw [hB1off t ht, mul_zero]
  have hC1' : φ (X y0 z'0) ∈ Cs := hCs _ (hφoff _) _ (fun t _ => by
      show φ (X y0 z'0) t = σ t * (A (X y0 z'0) t * B0 t)
      simp only [φ]; ring) (hM1 y0 z'0 hy0 hz'0) (hAB0off _)
  have hC2' : φ (X y0 z'1) ∈ Cs := hCs _ (hφoff _) _ (fun t _ => by
      show φ (X y0 z'1) t = σ t * (A (X y0 z'1) t * B0 t)
      simp only [φ]; ring) (hM1 y0 z'1 hy0 hz'1) (hAB0off _)
  have hC3' : τ * φ (X y1 z'0) ∈ Cs := hCs _ (fun t ht => by rw [hτφ, hB1off t ht, mul_zero]) _
    (fun t _ => by
      show (τ * φ (X y1 z'0)) t = σ t * (A (X y1 z'0) t * B1 t)
      rw [hτφ]; ring) (hM1 y1 z'0 hy1 hz'0) (hAB1off _)
  have hC4' : τ * φ (X y1 z'1) ∈ Cs := hCs _ (fun t ht => by rw [hτφ, hB1off t ht, mul_zero]) _
    (fun t _ => by
      show (τ * φ (X y1 z'1)) t = σ t * (A (X y1 z'1) t * B1 t)
      rw [hτφ]; ring) (hM1 y1 z'1 hy1 hz'1) (hAB1off _)
  have hC5' : τ * φ (X y0 z'0) + φ (X y1 z'0) ∈ Cs := hCs _
    (fun t ht => by rw [Pi.add_apply, hτφ, hφoff _ t ht, hB1off t ht]; ring) _
    (fun t _ => by
      show (τ * φ (X y0 z'0) + φ (X y1 z'0)) t =
        σ t * (A (X y0 z'0) t * B1 t + A (X y1 z'0) t * B0 t)
      rw [Pi.add_apply, hτφ]; simp only [φ]; ring) (hM1pol z'0 hz'0)
    (fun t ht => by
      show A (X y0 z'0) t * B1 t + A (X y1 z'0) t * B0 t = 0
      rw [hB0off t ht, hB1off t ht]; ring)
  have hC6' : τ * φ (X y0 z'1) + φ (X y1 z'1) ∈ Cs := hCs _
    (fun t ht => by rw [Pi.add_apply, hτφ, hφoff _ t ht, hB1off t ht]; ring) _
    (fun t _ => by
      show (τ * φ (X y0 z'1) + φ (X y1 z'1)) t =
        σ t * (A (X y0 z'1) t * B1 t + A (X y1 z'1) t * B0 t)
      rw [Pi.add_apply, hτφ]; simp only [φ]; ring) (hM1pol z'1 hz'1)
    (fun t ht => by
      show A (X y0 z'1) t * B1 t + A (X y1 z'1) t * B0 t = 0
      rw [hB0off t ht, hB1off t ht]; ring)
  -- independence and the six-zero exclusion
  have hInd : ∀ c00 c01 c10 c11 : F,
      c00 • φ (X y0 z'0) + c01 • φ (X y0 z'1) + c10 • φ (X y1 z'0) + c11 • φ (X y1 z'1) = 0 →
      c00 = 0 ∧ c01 = 0 ∧ c10 = 0 ∧ c11 = 0 := by
    intro c00 c01 c10 c11 h
    apply hXind y0 hy0 y1 hy1 z'0 hz'0 z'1 hz'1 hyind hz'ind
    intro t ht
    have h' := congrFun h t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, φ] at h'
    have hsb : σ t * B0 t ≠ 0 := mul_ne_zero (hσS t ht) (hB0S t ht)
    simp only [dot_add_right', dot_smul_right']
    have : (σ t * B0 t) * (c00 * A (X y0 z'0) t + c01 * A (X y0 z'1) t + c10 * A (X y1 z'0) t + c11 * A (X y1 z'1) t) = 0 := by
      linear_combination h'
    exact (mul_eq_zero.mp this).resolve_left hsb
  have hφ00 : ∀ C ⊆ S, 6 ≤ C.card → (∀ t ∈ C, φ (X y0 z'0) t = 0) → False := by
    intro C hCS hC6' hz
    have hker : (X y0 z'0) ∈ labelKernel d.a C := by
      refine (mem_labelKernel _ _ _).mpr fun t ht => ?_
      have h := hz t ht
      simp only [φ] at h
      have hsb : σ t * B0 t ≠ 0 := mul_ne_zero (hσS t (hCS ht)) (hB0S t (hCS ht))
      have : (σ t * B0 t) * A (X y0 z'0) t = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left hsb
    have hle : labelKernel d.a S ≤ labelKernel d.a C := by
      intro x hx
      exact (mem_labelKernel _ _ _).mpr fun t ht => (mem_labelKernel _ _ _).mp hx t (hCS ht)
    have hrC := six_le_finrank_labelSpan d.a hSixA hC6'
    have hrCS := Submodule.finrank_mono (labelSpan_mono (F := F) d.a hCS)
    have hkC := labelKernel_finrank d.a C
    have hkS := labelKernel_finrank d.a S
    have heq : labelKernel d.a S = labelKernel d.a C :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [← heq] at hker
    have h := hXind y0 hy0 y1 hy1 z'0 hz'0 z'1 hz'1 hyind hz'ind 1 0 0 0 (fun t ht => by
      simp only [one_smul, zero_smul, add_zero]
      exact (mem_labelKernel _ _ _).mp hker t ht)
    exact one_ne_zero h.1
  -- the remaining hypotheses of the shift obstruction
  have hBs3 := finrank_labelRelations_le_three d.b hSixB (fun _ => 1) S hS (fun _ _ => one_ne_zero)
  have hCs3 := finrank_labelRelations_le_three d.c hSixC σinv S hS
    (fun t ht => inv_ne_zero (hσS t ht))
  have hBsPerp : ∀ l ∈ Bs, ∑ t, l t * B0 t = 0 := by
    rintro l ⟨-, hl⟩
    have h := congrArg (fun u => dot u y0) hl
    simp only [dot_sum_smul, mul_one] at h
    rw [show dot (0 : Vec 8 F) y0 = 0 by simp [dot]] at h
    exact h
  have hCsPerp : ∀ l ∈ Cs, ∑ t, l t * B0 t = 0 := by
    rintro l ⟨hlS, hl⟩
    have h := congrArg (fun u => dot u z'0) hl
    simp only [dot_sum_smul] at h
    rw [show dot (0 : Vec 8 F) z'0 = 0 by simp [dot]] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ S
    · change l t * B0 t = l t * σinv t * C0 t
      rw [hσ0 t]
      simp only [σinv]
      field_simp [hσS t ht]
    · rw [hlS t ht, zero_mul, zero_mul, zero_mul]
  exact nine_label_shift_contradiction S hS τ B0 hτinj hB0S Bs Cs hBs3 hCs3
    (fun l hl => hl.1) (fun l hl => hl.1) hBsPerp hCsPerp (φ (X y0 z'0)) (φ (X y0 z'1)) (φ (X y1 z'0)) (φ (X y1 z'1))
    hInd hφ00 hB1 hB2 hB3 hB4 hB5 hB6 hC1' hC2' hC3' hC4' hC5' hC6'

end SixWiseFlat

end OctonionRank
