import OctonionRank.Core
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.LinearCombination

namespace OctonionRank

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def bilinearProduct (a b : Dual F V) : LinearMap.BilinForm F V :=
  LinearMap.mk₂ F (fun x y => a x * b y)
    (fun x x' y => by simp [map_add, add_mul])
    (fun s x y => by simp [map_smul, mul_assoc])
    (fun x y y' => by simp [map_add, mul_add])
    (fun s x y => by simp [map_smul, mul_left_comm])

@[simp] theorem bilinearProduct_apply (a b : Dual F V) (x y : V) :
    bilinearProduct a b x y = a x * b y := rfl

def bilinearDiagonal : LinearMap.BilinForm F V →ₗ[F] (V → F) where
  toFun Q x := Q x x
  map_add' Q R := by funext x; rfl
  map_smul' s Q := by funext x; rfl

@[simp] theorem bilinearDiagonal_apply (Q : LinearMap.BilinForm F V) (x : V) :
    bilinearDiagonal Q x = Q x x := rfl

def bilinearEvaluation (x y : V) : LinearMap.BilinForm F V →ₗ[F] F where
  toFun Q := Q x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem bilinearEvaluation_apply (x y : V) (Q : LinearMap.BilinForm F V) :
    bilinearEvaluation x y Q = Q x y := rfl

theorem product_polarization (a b : Dual F V) (x y : V) :
    a (x + y) * b (x + y) - a x * b x - a y * b y =
      a x * b y + a y * b x := by
  rw [map_add, map_add]
  ring

/-- A nonzero pair of linear factors must both vanish in a direction where
their product and its polarization vanish. -/
theorem product_factors_vanish (a b : Dual F V)
    (ha : a ≠ 0) (hb : b ≠ 0) {x : V}
    (hDiag : a x * b x = 0)
    (hPolar : ∀ y, a x * b y + a y * b x = 0) :
    a x = 0 ∧ b x = 0 := by
  rcases mul_eq_zero.mp hDiag with hx | hx
  · refine ⟨hx, ?_⟩
    by_contra hne
    apply ha
    ext y
    have h := hPolar y
    rw [hx, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hne
  · refine ⟨?_, hx⟩
    by_contra hne
    apply hb
    ext y
    have h := hPolar y
    rw [hx, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hne

theorem product_diagonal_ne_zero (a b : Dual F V) (ha : a ≠ 0) (hb : b ≠ 0) :
    bilinearDiagonal (bilinearProduct a b) ≠ 0 := by
  intro hz
  have h (v : V) : a v * b v = 0 := congrFun hz v
  apply ha
  ext x
  refine (product_factors_vanish a b ha hb (h x) fun y => ?_).1
  rw [← product_polarization, h, h, h, sub_zero, sub_zero]

theorem product_factors_vanish_of_pencil
    (a b c d e f : Dual F V) (ha : a ≠ 0) (hb : b ≠ 0)
    (s t : F) (h : ∀ x, a x * b x = s * (c x * d x) + t * (e x * f x))
    {x : V} (hc : c x = 0) (hd : d x = 0) (he : e x = 0) (hf : f x = 0) :
    a x = 0 ∧ b x = 0 := by
  apply product_factors_vanish a b ha hb
  · simp [h x, hc, hd, he, hf]
  · intro y
    rw [← product_polarization a b, h (x + y), h x, h y]
    simp [map_add, hc, hd, he, hf]

theorem product_polar_of_pencil
    (a b c d e f : Dual F V) (s t : F)
    (h : ∀ x, a x * b x = s * (c x * d x) + t * (e x * f x)) (x y : V) :
    a x * b y + a y * b x =
      s * (c x * d y + c y * d x) + t * (e x * f y + e y * f x) := by
  rw [← product_polarization a b, h (x + y), h x, h y]
  simp only [map_add]
  ring

theorem alternating_form_nonzero_at {n : ℕ} (hn : 2 ≤ n)
    (x : Vec n F) (hx : x ≠ 0) :
    ∃ Q : LinearMap.BilinForm F (Vec n F), (∀ v, Q v v = 0) ∧ ∃ y, Q x y ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hCard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hCard
  obtain ⟨j, hj⟩ := exists_ne i
  let a : Dual F (Vec n F) := LinearMap.proj i
  let b : Dual F (Vec n F) := LinearMap.proj j
  refine ⟨bilinearProduct a b - bilinearProduct b a, ?_, Pi.single j 1, ?_⟩
  · intro v
    change a v * b v - b v * a v = 0
    ring
  · change x i * (Pi.single j 1 : Vec n F) j - x j * (Pi.single j 1 : Vec n F) i ≠ 0
    simpa [Pi.single_apply, Ne.symm hj] using hi

def productSpan {ι : Type*} (a b : ι → Dual F V) : Submodule F (LinearMap.BilinForm F V) :=
  Submodule.span F (Set.range fun i => bilinearProduct (a i) (b i))

theorem productSpan_eval_zero {ι : Type*} (a b : ι → Dual F V)
    {x y : V} (h : ∀ i, a i x * b i y = 0)
    {Q : LinearMap.BilinForm F V} (hQ : Q ∈ productSpan a b) : Q x y = 0 := by
  have hIncl : productSpan a b ≤ (bilinearEvaluation x y).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hIncl hQ

theorem productSpan_pencil_common_kernel_impossible {ι : Type*} {n : ℕ} (hn : 2 ≤ n)
    (a b : ι → Dual F (Vec n F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (c d e f : Dual F (Vec n F))
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec n F), (∀ v, Q v v = 0) → Q ∈ productSpan a b)
    (hPencil : ∀ i, ∃ s t : F, ∀ x, a i x * b i x = s * (c x * d x) + t * (e x * f x))
    {x : Vec n F} (hx : x ≠ 0) (hc : c x = 0) (hd : d x = 0) (he : e x = 0) (hf : f x = 0) :
    False := by
  obtain ⟨Q, hQ, y, hy⟩ := alternating_form_nonzero_at hn x hx
  apply hy
  apply productSpan_eval_zero a b _ (hAlt Q hQ)
  intro i
  obtain ⟨s, t, hi⟩ := hPencil i
  rw [(product_factors_vanish_of_pencil _ _ _ _ _ _ (ha i) (hb i) s t hi hc hd he hf).1,
    zero_mul]

theorem productSpan_line_impossible {ι : Type*} {n : ℕ} (hn : 3 ≤ n)
    (a b : ι → Dual F (Vec n F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (c d : Dual F (Vec n F))
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec n F), (∀ v, Q v v = 0) → Q ∈ productSpan a b)
    (hLine : ∀ i, ∃ s : F, ∀ x, a i x * b i x = s * (c x * d x)) :
    False := by
  have hDim : finrank F (F × F) < finrank F (Vec n F) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := c.prod d) hDim)
  have hz : (c x, d x) = (0, 0) := hx
  apply productSpan_pencil_common_kernel_impossible (by omega) a b ha hb c d 0 0 hAlt
    (fun i => ?_) hx0 (congrArg Prod.fst hz) (congrArg Prod.snd hz)
    (LinearMap.zero_apply _) (LinearMap.zero_apply _)
  obtain ⟨s, hs⟩ := hLine i
  exact ⟨s, 0, by simpa using hs⟩

theorem productSpan_pencil_impossible {ι : Type*}
    (a b : ι → Dual F (Vec 4 F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (c d e f : Dual F (Vec 4 F))
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec 4 F), (∀ v, Q v v = 0) → Q ∈ productSpan a b)
    (hPencil : ∀ i, ∃ s t : F, ∀ x, a i x * b i x = s * (c x * d x) + t * (e x * f x)) :
    False := by
  let L : Vec 4 F →ₗ[F] F × F × F × F := c.prod (d.prod (e.prod f))
  have hValues (x : Vec 4 F) : L x = (c x, d x, e x, f x) := rfl
  have hInj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    refine le_antisymm (fun x hx => ?_) bot_le
    have hz : (c x, d x, e x, f x) = (0, 0, 0, 0) := hx
    have hc : c x = 0 := congrArg Prod.fst hz
    have hd : d x = 0 := congrArg (fun z => z.2.1) hz
    have he : e x = 0 := congrArg (fun z => z.2.2.1) hz
    have hf : f x = 0 := congrArg (fun z => z.2.2.2) hz
    rw [Submodule.mem_bot]
    by_contra hx0
    exact productSpan_pencil_common_kernel_impossible (by decide) a b ha hb c d e f hAlt hPencil
      hx0 hc hd he hf
  have hSurj : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) ?_).1 hInj
    simp [Module.finrank_fintype_fun_eq_card, Module.finrank_prod]
  obtain ⟨u, hu⟩ := hSurj (1, 0, 0, 0)
  obtain ⟨v, hv⟩ := hSurj (0, 1, 0, 0)
  obtain ⟨w, hw⟩ := hSurj (0, 0, 1, 0)
  obtain ⟨z, hz⟩ := hSurj (0, 0, 0, 1)
  rw [hValues] at hu hv hw hz
  have hu' : c u = 1 ∧ d u = 0 ∧ e u = 0 ∧ f u = 0 := by simpa using hu
  have hw' : c w = 0 ∧ d w = 0 ∧ e w = 1 ∧ f w = 0 := by simpa using hw
  obtain ⟨hcu, hdu, heu, hfu⟩ := hu'
  obtain ⟨hcw, hdw, hew, hfw⟩ := hw'
  let Q := bilinearProduct c e - bilinearProduct e c
  have hQ : Q ∈ productSpan a b := by
    apply hAlt
    intro x
    change c x * e x - e x * c x = 0
    ring
  have hZero : Q u w = 0 := by
    apply productSpan_eval_zero a b _ hQ
    intro i
    obtain ⟨s, t, hi⟩ := hPencil i
    by_cases hs : s = 0
    · have hF := product_factors_vanish_of_pencil (a i) (b i) 0 0 e f (ha i) (hb i)
        0 t (by simpa [hs] using hi) (x := u)
        (LinearMap.zero_apply _) (LinearMap.zero_apply _) heu hfu
      rw [hF.1, zero_mul]
    · by_cases ht : t = 0
      · have hF := product_factors_vanish_of_pencil (a i) (b i) c d 0 0 (ha i) (hb i)
          s 0 (by simpa [ht] using hi) (x := w)
          hcw hdw (LinearMap.zero_apply _) (LinearMap.zero_apply _)
        rw [hF.2, mul_zero]
      · have hDim : finrank F (F × F) < finrank F (Vec 4 F) := by
          simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (LinearMap.ker_ne_bot_of_finrank_lt (f := (a i).prod (b i)) hDim)
        have hxx : (a i x, b i x) = (0, 0) := hx
        have hx₁ : a i x = 0 := congrArg Prod.fst hxx
        have hx₂ : b i x = 0 := congrArg Prod.snd hxx
        have hP (y : Vec 4 F) :
            s * (c x * d y + c y * d x) + t * (e x * f y + e y * f x) = 0 := by
          rw [← product_polar_of_pencil _ _ _ _ _ _ _ _ hi, hx₁, hx₂, zero_mul, mul_zero, add_zero]
        have hv' : c v = 0 ∧ d v = 1 ∧ e v = 0 ∧ f v = 0 := by simpa using hv
        have hz' : c z = 0 ∧ d z = 0 ∧ e z = 0 ∧ f z = 1 := by simpa using hz
        have hc : c x = 0 := by
          have hh := hP v
          simp [hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2] at hh
          exact hh.resolve_left hs
        have hd : d x = 0 := by
          have hh := hP u
          simp [hcu, hdu, heu, hfu] at hh
          exact hh.resolve_left hs
        have he : e x = 0 := by
          have hh := hP z
          simp [hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2] at hh
          exact hh.resolve_left ht
        have hf : f x = 0 := by
          have hh := hP w
          simp [hcw, hdw, hew, hfw] at hh
          exact hh.resolve_left ht
        have hL : L x = L 0 := by simp [hValues, hc, hd, he, hf]
        exact (hx0 (hInj hL)).elim
  change c u * e w - e u * c w = 0 at hZero
  simp [hcu, hew, heu, hcw] at hZero

def diagonalProductSpan {ι : Type*} (a b : ι → Dual F V) : Submodule F (V → F) :=
  (productSpan a b).map bilinearDiagonal

theorem diagonalProductSpan_eq_span {ι : Type*} (a b : ι → Dual F V) :
    diagonalProductSpan a b = Submodule.span F (Set.range
      fun i => bilinearDiagonal (bilinearProduct (a i) (b i))) := by
  rw [diagonalProductSpan, productSpan, Submodule.map_span]
  apply congrArg (Submodule.span F)
  ext q
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩

instance {ι : Type*} [Finite ι] (a b : ι → Dual F V) : Module.Finite F (diagonalProductSpan a b) := by
  rw [diagonalProductSpan_eq_span]
  exact Module.Finite.span_of_finite F (Set.finite_range _)

theorem diagonalProductSpan_finrank_ge_two {ι : Type*} [Finite ι] [Nonempty ι] {n : ℕ} (hn : 3 ≤ n)
    (a b : ι → Dual F (Vec n F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec n F), (∀ v, Q v v = 0) → Q ∈ productSpan a b) :
    2 ≤ finrank F (diagonalProductSpan a b) := by
  classical
  by_contra! h
  let i : ι := Classical.choice ‹Nonempty ι›
  let p := bilinearDiagonal (bilinearProduct (a i) (b i))
  let S := Submodule.span F ({p} : Set (Vec n F → F))
  have hp : p ≠ 0 := product_diagonal_ne_zero (a i) (b i) (ha i) (hb i)
  have hdim : finrank F S = 1 := finrank_span_singleton hp
  have hle : S ≤ diagonalProductSpan a b := by
    rw [diagonalProductSpan_eq_span]
    exact Submodule.span_le.mpr fun q hq => Submodule.subset_span
      ⟨i, (Set.mem_singleton_iff.mp hq).symm⟩
  have he : S = diagonalProductSpan a b :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  apply productSpan_line_impossible hn a b ha hb (a i) (b i) hAlt
  intro j
  have hj : bilinearDiagonal (bilinearProduct (a j) (b j)) ∈ S := by
    rw [he, diagonalProductSpan_eq_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hj
  exact ⟨s, fun x => (congrFun hs x).symm⟩

theorem diagonalProductSpan_finrank_ge_three {ι : Type*} [Finite ι] [Nonempty ι]
    (a b : ι → Dual F (Vec 4 F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec 4 F), (∀ v, Q v v = 0) → Q ∈ productSpan a b) :
    3 ≤ finrank F (diagonalProductSpan a b) := by
  classical
  by_contra! h
  let diag (i : ι) := bilinearDiagonal (bilinearProduct (a i) (b i))
  let i : ι := Classical.choice ‹Nonempty ι›
  let p := diag i
  have hp : p ≠ 0 := product_diagonal_ne_zero (a i) (b i) (ha i) (hb i)
  obtain ⟨j, hj⟩ : ∃ j, diag j ∉ Submodule.span F ({p} : Set (Vec 4 F → F)) := by
    by_contra! hAll
    have hle : diagonalProductSpan a b ≤ Submodule.span F ({p} : Set (Vec 4 F → F)) := by
      rw [diagonalProductSpan_eq_span]
      apply Submodule.span_le.mpr
      rintro q ⟨i, rfl⟩
      exact hAll i
    have hOne := Submodule.finrank_mono hle
    rw [finrank_span_singleton hp] at hOne
    have hTwo := diagonalProductSpan_finrank_ge_two (by decide) a b ha hb hAlt
    omega
  let q := diag j
  have hLI : LinearIndependent F ![p, q] := by
    apply (LinearIndependent.pair_iff' hp).2
    intro c he
    exact hj (Submodule.mem_span_singleton.mpr ⟨c, he⟩)
  let S := Submodule.span F ({p, q} : Set (Vec 4 F → F))
  have hSet : Set.range ![p, q] = {p, q} := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hDim : finrank F S = 2 := by
    change finrank F (Submodule.span F ({p, q} : Set (Vec 4 F → F))) = 2
    rw [← hSet, finrank_span_eq_card hLI, Fintype.card_fin]
  have hle : S ≤ diagonalProductSpan a b := by
    rw [diagonalProductSpan_eq_span]
    apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.subset_span ⟨j, rfl⟩
  have he : S = diagonalProductSpan a b :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  apply productSpan_pencil_impossible a b ha hb (a i) (b i) (a j) (b j) hAlt
  intro k
  have hk : diag k ∈ S := by
    rw [he, diagonalProductSpan_eq_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨s, t, hk⟩ := Submodule.mem_span_pair.mp hk
  exact ⟨s, t, fun v => (congrFun hk v).symm⟩

abbrev AlternatingPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def elementaryAlternating {n : ℕ} (ij : AlternatingPair n) :
    LinearMap.BilinForm F (Vec n F) :=
  bilinearProduct (LinearMap.proj ij.1.1) (LinearMap.proj ij.1.2) -
    bilinearProduct (LinearMap.proj ij.1.2) (LinearMap.proj ij.1.1)

theorem elementaryAlternating_isAlt {n : ℕ} (ij : AlternatingPair n) (x : Vec n F) :
    elementaryAlternating ij x x = 0 := by
  change x ij.1.1 * x ij.1.2 - x ij.1.2 * x ij.1.1 = 0
  ring

theorem elementaryAlternating_eval {n : ℕ} (ij kl : AlternatingPair n) :
    (elementaryAlternating kl : LinearMap.BilinForm F (Vec n F))
      (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) = if ij = kl then 1 else 0 := by
  classical
  have hNotSwap : ¬ (kl.1.2 = ij.1.1 ∧ kl.1.1 = ij.1.2) := by
    rintro ⟨h1, h2⟩
    have h := kl.2
    rw [h1, h2] at h
    exact (not_lt_of_ge (le_of_lt ij.2)) h
  change (Pi.single ij.1.1 1 : Vec n F) kl.1.1 * (Pi.single ij.1.2 1 : Vec n F) kl.1.2 -
    (Pi.single ij.1.1 1 : Vec n F) kl.1.2 * (Pi.single ij.1.2 1 : Vec n F) kl.1.1 = _
  by_cases h : ij = kl
  · subst kl
    simp [Ne.symm (ne_of_lt ij.2), ne_of_lt ij.2]
  · have hNotId : ¬ (kl.1.1 = ij.1.1 ∧ kl.1.2 = ij.1.2) := by
      rintro ⟨h1, h2⟩
      exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    rcases not_and_or.mp hNotId with h1 | h1 <;>
      rcases not_and_or.mp hNotSwap with h2 | h2 <;> simp [Pi.single_apply, h, h1, h2]

set_option maxHeartbeats 1000000 in
theorem elementaryAlternating_linearIndependent (n : ℕ) :
    LinearIndependent F (elementaryAlternating (F := F) (n := n)) := by
  classical
  let f (ij : AlternatingPair n) : Dual F (LinearMap.BilinForm F (Vec n F)) :=
    bilinearEvaluation (Pi.single ij.1.1 1) (Pi.single ij.1.2 1)
  refine @LinearIndependent.of_pairwise_dual_eq_zero_one (AlternatingPair n) F
    (LinearMap.BilinForm F (Vec n F)) _ (inferInstance) _ elementaryAlternating f ?_ ?_
  · intro ij kl h
    change elementaryAlternating kl (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) = 0
    simp only [elementaryAlternating_eval, h, ite_false]
  · intro ij
    change elementaryAlternating ij (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) = 1
    simp only [elementaryAlternating_eval, ite_true, eq_self]

theorem diagonalProductSpan_plus_alternating_le_span {ι : Type*} [Fintype ι] {n : ℕ}
    (a b : ι → Dual F (Vec n F))
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec n F), (∀ v, Q v v = 0) → Q ∈ productSpan a b) :
    finrank F (diagonalProductSpan a b) + Fintype.card (AlternatingPair n) ≤
      finrank F (productSpan a b) := by
  classical
  let J := productSpan a b
  let : Module.Finite F J := Module.Finite.span_of_finite F (Set.finite_range _)
  let I := diagonalProductSpan a b
  let : AddCommGroup J :=
    @Submodule.addCommGroup F (LinearMap.BilinForm F (Vec n F)) _ (inferInstance) _ J
  let f : J →ₗ[F] I := (bilinearDiagonal.domRestrict J).codRestrict I
    (fun Q => Submodule.mem_map.mpr ⟨Q, Q.2, rfl⟩)
  let g (ij : AlternatingPair n) : f.ker :=
    ⟨⟨elementaryAlternating ij, hAlt _ (elementaryAlternating_isAlt ij)⟩,
      Subtype.ext (funext (elementaryAlternating_isAlt ij))⟩
  have hLI : LinearIndependent F g := by
    exact LinearIndependent.of_comp (J.subtype.comp f.ker.subtype) (elementaryAlternating_linearIndependent n)
  have hK := hLI.fintype_card_le_finrank
  have hR : Function.Surjective f := by
    intro i
    obtain ⟨Q, hQ, hQi⟩ := Submodule.mem_map.mp i.2
    exact ⟨⟨Q, hQ⟩, Subtype.ext hQi⟩
  have hd := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥J) (V₂ := ↥I) f
  rw [LinearMap.range_eq_top.mpr hR, finrank_top] at hd
  exact (Nat.add_le_add_left hK _).trans_eq hd

theorem diagonalProductSpan_plus_alternating_le_card {ι : Type*} [Fintype ι] {n : ℕ}
    (a b : ι → Dual F (Vec n F))
    (hAlt : ∀ Q : LinearMap.BilinForm F (Vec n F), (∀ v, Q v v = 0) → Q ∈ productSpan a b) :
    finrank F (diagonalProductSpan a b) + Fintype.card (AlternatingPair n) ≤ Fintype.card ι :=
  (diagonalProductSpan_plus_alternating_le_span a b hAlt).trans (finrank_range_le_card _)

theorem alternating_form_skew (Q : LinearMap.BilinForm F V) (h : ∀ x, Q x x = 0) (x y : V) :
    Q x y = -Q y x := by
  have he := h (x + y)
  change Q (x + y) (x + y) = 0 at he
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at he
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using he)

theorem alternating_form_sum {n : ℕ} (Q : LinearMap.BilinForm F (Vec n F))
    (h : ∀ x, Q x x = 0) :
    Q = ∑ ij : AlternatingPair n,
      Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) • elementaryAlternating ij := by
  classical
  let P : LinearMap.BilinForm F (Vec n F) :=
    ∑ ij : AlternatingPair n, Q (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) • elementaryAlternating ij
  have hP (x : Vec n F) : P x x = 0 := by
    change bilinearEvaluation x x P = 0
    simp [P, map_sum, map_smul, elementaryAlternating_isAlt]
  have hUpper (i j : Fin n) (hij : i < j) :
      Q (Pi.single i 1) (Pi.single j 1) = P (Pi.single i 1) (Pi.single j 1) := by
    let ij : AlternatingPair n := ⟨(i, j), hij⟩
    change Q (Pi.single i 1) (Pi.single j 1) = bilinearEvaluation
      (Pi.single ij.1.1 1) (Pi.single ij.1.2 1) P
    simp only [P, map_sum, map_smul, bilinearEvaluation_apply, elementaryAlternating_eval,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  change Q = P
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun F (Fin n))
  intro i j
  simp only [Pi.basisFun_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hUpper i j hij
  · subst j
    rw [h, hP]
  · rw [alternating_form_skew Q h (Pi.single i 1) (Pi.single j 1),
      alternating_form_skew P hP (Pi.single i 1) (Pi.single j 1), hUpper j i hij]

theorem alternating_mem_of_elementary {n : ℕ}
    (J : Submodule F (LinearMap.BilinForm F (Vec n F)))
    (hJ : ∀ ij, elementaryAlternating ij ∈ J)
    (Q : LinearMap.BilinForm F (Vec n F)) (h : ∀ x, Q x x = 0) : Q ∈ J := by
  rw [alternating_form_sum Q h]
  exact J.sum_mem fun ij _ => J.smul_mem _ (hJ ij)

theorem exterior_three_length {ι : Type*} [Fintype ι]
    (a b : ι → Dual F (Vec 3 F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : ∀ ij, elementaryAlternating ij ∈ productSpan a b) :
    5 ≤ Fintype.card ι := by
  have hAlt := alternating_mem_of_elementary (productSpan a b) h
  have hd := diagonalProductSpan_plus_alternating_le_card a b hAlt
  have hn : Fintype.card (AlternatingPair 3) = 3 := by decide
  rw [hn] at hd
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have htwo := diagonalProductSpan_finrank_ge_two (by decide) a b ha hb hAlt
  omega

theorem exterior_four_length {ι : Type*} [Fintype ι]
    (a b : ι → Dual F (Vec 4 F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : ∀ ij, elementaryAlternating ij ∈ productSpan a b) :
    9 ≤ Fintype.card ι := by
  have hAlt := alternating_mem_of_elementary (productSpan a b) h
  have hd := diagonalProductSpan_plus_alternating_le_card a b hAlt
  have hn : Fintype.card (AlternatingPair 4) = 6 := by decide
  rw [hn] at hd
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hthree := diagonalProductSpan_finrank_ge_three a b ha hb hAlt
  omega

theorem exterior_four_length_nine_dimensions {ι : Type*} [Fintype ι]
    (a b : ι → Dual F (Vec 4 F)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : ∀ ij, elementaryAlternating ij ∈ productSpan a b) (hCard : Fintype.card ι = 9) :
    LinearIndependent F (fun i => bilinearProduct (a i) (b i)) ∧
      finrank F (diagonalProductSpan a b) = 3 := by
  have hAlt := alternating_mem_of_elementary (productSpan a b) h
  have hd := diagonalProductSpan_plus_alternating_le_span a b hAlt
  have hn : Fintype.card (AlternatingPair 4) = 6 := by decide
  rw [hn] at hd
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hLower := diagonalProductSpan_finrank_ge_three a b ha hb hAlt
  have hUpper : finrank F (productSpan a b) ≤ Fintype.card ι := finrank_range_le_card _
  have hSpan : finrank F (productSpan a b) = Fintype.card ι := by omega
  refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr hSpan.symm, by omega⟩

end OctonionRank
