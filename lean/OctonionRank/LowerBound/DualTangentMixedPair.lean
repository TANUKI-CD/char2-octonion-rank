import OctonionRank.LowerBound.DualNumberVectors
import OctonionRank.LowerBound.TangentMixedPair

namespace OctonionRank
namespace SixWiseFlat

open Module DualNumberVectors TrivSqZeroExt
open scoped DualNumber

variable {F : Type*} [Field F]

private instance [CharP F 2] : CharP F[ε] 2 :=
  charP_of_injective_ringHom (f := inlHom F F) (fun _ _ h => congrArg fst h) 2

private def dualDecomposition {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    Decomposition (zornTensor : Tensor 8 8 8 F[ε]) r where
  a i := constant (d.a i)
  b i := constant (d.b i)
  c i := constant (d.c i)
  coefficients i j o := by
    rw [← map_zornTensor (inlHom F F), d.coefficients, map_sum]
    simp [constant, map_mul]

private theorem fstDot {m : ℕ} (u v : Vec m F[ε]) :
    (dot u v).fst = dot (residue u) (residue v) := by
  exact map_sum (fstHom F F F) _ _

private theorem residue_zorn (u v : Vec 8 F[ε]) :
    residue (zorn u v) = zorn (residue u) (residue v) :=
  map_zorn (fstHom F F F).toRingHom u v

private theorem residue_conjugate (u : Vec 8 F[ε]) :
    residue (zornConjugate u) = zornConjugate (residue u) := by
  funext j
  fin_cases j <;> rfl

private theorem residue_tangent_input {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (I : Finset (Fin r)) (p v : Vec 8 F[ε]) :
    residue (tangentLabelInput (dualDecomposition d) p I v) =
      tangentLabelInput d (residue p) I (residue v) := by
  funext j
  change (dot ((dualDecomposition d).a j) p * dot ((dualDecomposition d).b j) v).fst = _
  rw [fst_mul, fstDot, fstDot]
  rfl

private theorem residue_tangent_output {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (I : Finset (Fin r)) (v : I → F[ε]) :
    residue (tangentLabelOutput (dualDecomposition d) I v) =
      tangentLabelOutput d I (residue v) := by
  funext j
  change ((∑ k : I, v k • (dualDecomposition d).c k) j).fst =
    (∑ k : I, (v k).fst • d.c k) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (fstHom F F F).toRingHom (∑ k : I, v k * (dualDecomposition d).c k j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  rfl

private theorem dot_dual_point {n : ℕ} (b u v : Vec n F) :
    dot (constant b) (constant u + infinitesimal v) = ⟨dot b u, dot b v⟩ := by
  apply TrivSqZeroExt.ext
  · simp [fstDot]
  · change (∑ j, (inl (b j) : F[ε]) * (inl (u j) + inr (v j))).snd =
      ∑ j, b j * v j
    rw [← show ∀ (x : F[ε]), (sndHom F F) x = x.snd from fun _ => rfl]
    simp [map_sum]

private theorem polar_dual_point (p q y z : Vec 8 F) :
    zornPolar (constant p + infinitesimal q) (constant y + infinitesimal z) =
      ⟨zornPolar p y, zornPolar p z + zornPolar q y⟩ := by
  apply TrivSqZeroExt.ext
  · simp [zornPolar, constant, infinitesimal]
  · simp [zornPolar, constant, infinitesimal]
    ring

private theorem norm_dual_point (p q : Vec 8 F) :
    zornNorm (constant p + infinitesimal q) = ⟨zornNorm p, zornPolar p q⟩ := by
  apply TrivSqZeroExt.ext
  · simp [zornNorm, constant, infinitesimal]
  · simp [zornNorm, zornPolar, constant, infinitesimal]
    ring

private theorem residue_pair_columns (x y : Vec 8 F[ε]) (v : Vec 2 F[ε]) :
    residue (tangentPairColumns x y v) =
      tangentPairColumns (residue x) (residue y) (residue v) := rfl

private theorem residue_pair_rows (x y v : Vec 8 F[ε]) :
    residue (tangentPairRows x y v) =
      tangentPairRows (residue x) (residue y) (residue v) := by
  funext j
  fin_cases j
  · exact fstDot x v
  · exact fstDot y v

private theorem fstPolar (u v : Vec 8 F[ε]) :
    (zornPolar u v).fst = zornPolar (residue u) (residue v) := rfl

variable [CharP F 2]

/-- Pull the two-column null-slice test through a first-order lift. All
factor maps here are evaluated on the original label set at the residue. -/
private theorem dual_tangent_mixed_test [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d)
    {p : Vec 8 F} (hp : p ≠ 0) (hn : zornNorm p = 0)
    (hI : (activeLabels d p).card ≤ 12) (i j : Fin 18)
    {x y z : Vec 8 F[ε]} (hx : residue x = p) (hxN : zornNorm x = 0)
    (hx0 : ∀ k ∉ activeLabels d p, dot (constant (d.a k)) x = 0)
    (hxy : zornPolar x y = 0) (hxz : zornPolar x z = 0) (hyz : zornPolar y z = 1)
    (hAway : ∀ k ∉ activeLabels d p, k ≠ i → k ≠ j →
      dot (constant (d.a k)) y = 0 ∧ dot (constant (d.a k)) z = 0) :
    let A := tangentPairColumns (zorn (zornConjugate x) (constant (d.c i)))
      (zorn (zornConjugate x) (constant (d.c j)))
    let B := tangentPairRows (constant (d.b i)) (constant (d.b j))
    ∀ t, B (A t) = 0 := by
  classical
  dsimp only
  let I := activeLabels d p
  let dε := dualDecomposition d
  let P := zornLeft x
  let Q := zornLeft (zornConjugate x)
  let P₀ := zornLeft p
  let Q₀ := zornLeft (zornConjugate p)
  let C := tangentLabelOutput dε I
  let D := tangentLabelInput dε x I
  let C₀ := tangentLabelOutput d I
  let D₀ := tangentLabelInput d p I
  have hP (u : Vec 8 F[ε]) : residue (P u) = P₀ (residue u) := by
    change residue (zorn x u) = zorn p (residue u)
    rw [residue_zorn, hx]
  have hQ (u : Vec 8 F[ε]) : residue (Q u) = Q₀ (residue u) := by
    change residue (zorn (zornConjugate x) u) = zorn (zornConjugate p) (residue u)
    rw [residue_zorn, residue_conjugate, hx]
  have hC (v : I → F[ε]) : residue (C v) = C₀ (residue v) :=
    residue_tangent_output d I v
  have hD (v : Vec 8 F[ε]) : residue (D v) = D₀ (residue v) := by
    change residue (tangentLabelInput dε x I v) = _
    rw [residue_tangent_input, hx]
  have hPQ (u : Vec 8 F[ε]) : P (Q u) = 0 := by
    change zorn x (zorn (zornConjugate x) u) = 0
    rw [zorn_left_conjugate, hxN, zero_smul]
  have hQP (u : Vec 8 F[ε]) : Q (P u) = 0 := by
    change zorn (zornConjugate x) (zorn x u) = 0
    rw [zorn_conjugate_left, hxN, zero_smul]
  have hp' : zornConjugate p ≠ 0 := by
    intro hh
    apply hp
    rw [← zornConjugate_involutive p, hh]
    simp [zornConjugate]
  have hRange₀ : Q₀.ker = P₀.range := by
    simpa only [zornConjugate_involutive] using
      zornLeft_ker_eq_range_conjugate hp' (show zornNorm (zornConjugate p) = 0 by
        rwa [zornNorm_conjugate])
  have hRange := exact_lift P Q P₀ Q₀ hP hQ hQP hRange₀.le
  have hKer₀ : P₀.ker = Q₀.range := zornLeft_ker_eq_range_conjugate hp hn
  have hm : I.card = 12 := le_antisymm hI (twelve_active_of_no_short d hS hN hShort hp hn)
  obtain ⟨_, hB, hCspan⟩ := eleven_spans_of_no_short d hS hShort (by omega : 11 ≤ I.card)
  have hExact := tangent_active_exact d hp hn hm hB hCspan
  have hBase : C₀.ker ≤ (D₀.comp Q₀).range := by
    rw [LinearMap.range_comp, ← hKer₀]
    exact hExact.le
  have hFull := exact_lift (D.comp Q) C (D₀.comp Q₀) C₀
    (fun v => by change residue (D (Q v)) = D₀ (Q₀ (residue v)); rw [hD, hQ]) hC
    (fun v => by
      change C (D (Q v)) = 0
      rw [show C (D (Q v)) = zorn x (Q v) from tangentLabel_anchor dε I hx0 _]
      exact hPQ v) hBase
  have hFill : C.ker ≤ P.ker.map D := by
    rw [LinearMap.range_comp] at hFull
    exact hFull.trans (Submodule.map_mono (LinearMap.range_le_ker_iff.mpr (LinearMap.ext hPQ)))
  let A := tangentPairColumns (zorn (zornConjugate x) (constant (d.c i)))
    (zorn (zornConjugate x) (constant (d.c j)))
  let B := tangentPairRows (constant (d.b i)) (constant (d.b j))
  let A₀ := tangentPairColumns (zorn (zornConjugate p) (d.c i))
    (zorn (zornConjugate p) (d.c j))
  let B₀ := tangentPairRows (d.b i) (d.b j)
  have hA0 (v : Vec 2 F[ε]) : residue (A v) = A₀ (residue v) := by
    change residue (tangentPairColumns (zorn (zornConjugate x) (constant (d.c i)))
      (zorn (zornConjugate x) (constant (d.c j))) v) = _
    rw [residue_pair_columns, residue_zorn, residue_zorn, residue_conjugate,
      residue_constant, residue_constant, hx]
  have hB0 (v : Vec 8 F[ε]) : residue (B v) = B₀ (residue v) :=
    residue_pair_rows _ _ _
  have hAt : A.range ≤ Q.range := by
    rw [show A = tangentPairColumns _ _ from rfl, tangentPairColumns_range]
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h | h
    · exact ⟨constant (d.c i), h.symm⟩
    · exact ⟨constant (d.c j), (Set.mem_singleton_iff.mp h).symm⟩
  have hY0 : zornPolar p (residue y) = 0 := by
    simpa only [fstPolar, hx, fst_zero] using congrArg fst hxy
  have hZ0 : zornPolar p (residue z) = 0 := by
    simpa only [fstPolar, hx, fst_zero] using congrArg fst hxz
  have hYZ0 : zornPolar (residue y) (residue z) = 1 := by
    simpa only [fstPolar, fst_one] using congrArg fst hyz
  have hAway0 (k : Fin 18) (hk : k ∉ I) (hki : k ≠ i) (hkj : k ≠ j) :
      dot (d.a k) (residue y) = 0 ∧ dot (d.a k) (residue z) = 0 := by
    obtain ⟨hy, hz⟩ := hAway k hk hki hkj
    exact ⟨by simpa only [fstDot, residue_constant, fst_zero] using congrArg fst hy,
      by simpa only [fstDot, residue_constant, fst_zero] using congrArg fst hz⟩
  obtain ⟨hAi, hBs, hBA⟩ := field_tangent_mixed_test d hS hN hShort hp hn hI
    i j hY0 hZ0 hYZ0 hAway0
  have hCover (v : Vec 8 F[ε]) (hv : v ∈ Q.range) (hvB : B v = 0) : v ∈ A.range := by
    have hpv : zorn x v = 0 := by
      obtain ⟨u, rfl⟩ := hv
      exact hPQ u
    have hUnit (k : I) : IsUnit (dot (dε.a k) x) := by
      change IsUnit (dot (constant (d.a k)) x)
      apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      rw [fstDot, residue_constant, hx]
      exact isUnit_iff_ne_zero.mpr ((mem_activeLabels d p k).mp k.2)
    let w : I → F[ε]ˣ := fun k => (hUnit k).unit
    have hwu (k : I) : (w k : F[ε]) = dot (dε.a k) x := IsUnit.unit_spec _
    exact zorn_two_correction_cover dε I i j w hwu hx0 hAway hRange hFill hxy hxz hyz hpv
      (congrFun hvB 0) (congrFun hvB 1)
  exact columns_annihilated_in_range A B Q A₀ B₀ Q₀ hA0 hB0 hQ hAi hBs hBA hAt hCover

omit [CharP F 2] in
private theorem snd_mixed_dual (b c p q : Vec 8 F) :
    (dot (constant b) (zorn (zornConjugate (constant p + infinitesimal q))
      (constant c))).snd = dot b (zorn (zornConjugate q) c) := by
  have h : tangent (zorn (zornConjugate (constant p + infinitesimal q)) (constant c)) =
      zorn (zornConjugate q) c := by
    funext k
    fin_cases k <;> simp [tangent, zorn, zornConjugate, constant, infinitesimal]
  have he := dot_dual_point b
    (residue (zorn (zornConjugate (constant p + infinitesimal q)) (constant c)))
    (tangent (zorn (zornConjugate (constant p + infinitesimal q)) (constant c)))
  have hsplit (v : Vec 8 F[ε]) : constant (residue v) + infinitesimal (tangent v) = v := by
    funext k
    exact (v k).inl_fst_add_inr_snd_eq
  rw [hsplit] at he
  exact (congrArg snd he).trans (congrArg (dot b) h)

/-- At a tangent pencil the first-order null vector supplies the missing
direction of the two-column relation. -/
theorem mixed_pair_at_tangent_direction [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d)
    {p q m y z : Vec 8 F} (hp : p ≠ 0) (hn : zornNorm p = 0)
    (hI : (activeLabels d p).card ≤ 12) (i j : Fin 18)
    (hpq : zornPolar p q = 0) (hpm : zornPolar p m = 1)
    (hpy : zornPolar p y = 0) (hpz : zornPolar p z = 0) (hyz : zornPolar y z = 1)
    (hq0 : ∀ k ∉ activeLabels d p, dot (d.a k) q = 0)
    (hAway : ∀ k ∉ activeLabels d p, k ≠ i → k ≠ j →
      dot (d.a k) m = 0 ∧ dot (d.a k) y = 0 ∧ dot (d.a k) z = 0) :
    dot (d.b i) (zorn (zornConjugate q) (d.c i)) = 0 ∧
      dot (d.b i) (zorn (zornConjugate q) (d.c j)) = 0 := by
  let x := constant p + infinitesimal q
  let y' := constant y + infinitesimal (-(zornPolar q y) • m)
  let z' := constant z + infinitesimal (-(zornPolar q z) • m)
  have hx : residue x = p := by simp [x]
  have hn' : zornNorm x = 0 := by
    change zornNorm (constant p + infinitesimal q) = _
    rw [norm_dual_point, hn, hpq]
    rfl
  have hxy' : zornPolar x y' = 0 := by
    dsimp only [x, y']
    rw [polar_dual_point, hpy, zornPolar_smul_right, hpm, mul_one, neg_add_cancel]
    rfl
  have hxz' : zornPolar x z' = 0 := by
    dsimp only [x, z']
    rw [polar_dual_point, hpz, zornPolar_smul_right, hpm, mul_one, neg_add_cancel]
    rfl
  have hyz' : IsUnit (zornPolar y' z') := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    simp [fstPolar, y', z', hyz]
  let s : F[ε] := ↑(hyz'.unit⁻¹)
  have hyz'' : zornPolar y' (s • z') = 1 := by
    change ((zornPolarForm (R := F[ε])) y') (s • z') = 1
    rw [map_smul]
    change s * zornPolar y' z' = 1
    rw [← hyz'.unit_spec, Units.inv_mul]
  have hxz'' : zornPolar x (s • z') = 0 := by
    change ((zornPolarForm (R := F[ε])) x) (s • z') = 0
    rw [map_smul]
    change s * zornPolar x z' = 0
    rw [hxz', mul_zero]
  have hx0 (k : Fin 18) (hk : k ∉ activeLabels d p) : dot (constant (d.a k)) x = 0 := by
    have hk' : dot (d.a k) p = 0 := by simpa [mem_activeLabels] using hk
    dsimp only [x]
    rw [dot_dual_point, hk', hq0 k hk]
    rfl
  have hAway' (k : Fin 18) (hk : k ∉ activeLabels d p) (hki : k ≠ i) (hkj : k ≠ j) :
      dot (constant (d.a k)) y' = 0 ∧ dot (constant (d.a k)) (s • z') = 0 := by
    obtain ⟨hm, hY, hZ⟩ := hAway k hk hki hkj
    have hz0 : dot (constant (d.a k)) z' = 0 := by
      dsimp only [z']
      rw [dot_dual_point, hZ]
      have h : dot (d.a k) (-(zornPolar q z) • m) = 0 := by
        change dotLinear (d.a k) (-(zornPolar q z) • m) = 0
        rw [map_smul]
        change -(zornPolar q z) * dot (d.a k) m = 0
        rw [hm, mul_zero]
      rw [h]
      rfl
    refine ⟨?_, ?_⟩
    · dsimp only [y']
      rw [dot_dual_point, hY]
      have h : dot (d.a k) (-(zornPolar q y) • m) = 0 := by
        change dotLinear (d.a k) (-(zornPolar q y) • m) = 0
        rw [map_smul]
        change -(zornPolar q y) * dot (d.a k) m = 0
        rw [hm, mul_zero]
      rw [h]
      rfl
    · change dotLinear (constant (d.a k)) (s • z') = 0
      rw [map_smul]
      change s * dot (constant (d.a k)) z' = 0
      rw [hz0, mul_zero]
  have h := dual_tangent_mixed_test d hS hN hShort hp hn hI i j
    hx hn' hx0 hxy' hxz'' hyz'' hAway'
  dsimp only at h
  have hi := congrFun (h ![1, 0]) 0
  have hj := congrFun (h ![0, 1]) 0
  have hi' : dot (constant (d.b i)) (zorn (zornConjugate x) (constant (d.c i))) = 0 := by
    change dotLinear (constant (d.b i)) (zorn (zornConjugate x) (constant (d.c i))) = 0
    simpa [tangentPairRows, tangentPairColumns] using hi
  have hj' : dot (constant (d.b i)) (zorn (zornConjugate x) (constant (d.c j))) = 0 := by
    change dotLinear (constant (d.b i)) (zorn (zornConjugate x) (constant (d.c j))) = 0
    simpa [tangentPairRows, tangentPairColumns] using hj
  exact ⟨by simpa only [x, snd_mixed_dual, snd_zero] using congrArg snd hi',
    by simpa only [x, snd_mixed_dual, snd_zero] using congrArg snd hj'⟩

end SixWiseFlat
end OctonionRank
