-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.QuadraticForms.AxialInnerLieForwardRefutation

open scoped Matrix
open Matrix LieAlgebra OmegaMath.RationalSpinFactor D5.S3.QuadraticForms

private def jordanHalfSpectrum : Set ℚ := {1, 0, 1 / 2}

private def jordanHalfFusion (r t : ℚ) : Set ℚ :=
  if r = 1 then (if t = 0 then ∅ else {t})
  else if t = 1 then (if r = 0 then ∅ else {r})
  else if r = 0 then {t}
  else if t = 0 then {r}
  else {1, 0}

private theorem eigenspace_le_sum {A : Type} [AddCommGroup A] [Module ℚ A]
    (L : A →ₗ[ℚ] Module.End ℚ A) (a : A) {s : Set ℚ} {t : ℚ} (ht : t ∈ s) :
    Module.End.eigenspace (L a) t ≤ AxialSimplicity.eigenspaceSum L a s :=
  le_iSup (fun v : s => Module.End.eigenspace (L a) (v : ℚ)) ⟨t, ht⟩

private theorem spin_comm (x y : J (Fin 4)) : spinLeft x y = spinLeft y x := by
  simp only [spinLeft_apply, dotProduct_comm x.2 y.2, mul_comm x.1 y.1,
    add_comm (x.1 • y.2)]

private theorem spin_axis (a : J (Fin 4)) (ha : a ∈ signedAxes) :
    AxialSimplicity.IsPrimitiveAxis spinLeft jordanHalfSpectrum jordanHalfFusion a := by
  obtain ⟨ha0, haa, hline, hsum, h11, h10, h1h, h00, h0h, hhh⟩ :=
    signedAxes_are_axes a ha
  refine ⟨ha0, haa, hline, ?_, ?_⟩
  · apply top_unique
    rw [← hsum]
    exact sup_le
      (sup_le
        (eigenspace_le_sum spinLeft a (t := 1) (by simp [jordanHalfSpectrum]))
        (eigenspace_le_sum spinLeft a (t := 0) (by simp [jordanHalfSpectrum])))
      (eigenspace_le_sum spinLeft a (t := 1 / 2) (by simp [jordanHalfSpectrum]))
  · intro r hr t ht x hx y hy
    simp only [jordanHalfSpectrum, Set.mem_insert_iff, Set.mem_singleton_iff] at hr ht
    rcases hr with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact eigenspace_le_sum spinLeft a (t := 1)
        (by norm_num [jordanHalfSpectrum, jordanHalfFusion])
        (h11 x hx y hy)
    · rw [h10 x hx y hy]
      exact Submodule.zero_mem _
    · exact eigenspace_le_sum spinLeft a (t := 1 / 2)
        (by norm_num [jordanHalfSpectrum, jordanHalfFusion])
        (h1h x hx y hy)
    · rw [spin_comm x y, h10 y hy x hx]
      exact Submodule.zero_mem _
    · exact eigenspace_le_sum spinLeft a (t := 0)
        (by norm_num [jordanHalfSpectrum, jordanHalfFusion])
        (h00 x hx y hy)
    · exact eigenspace_le_sum spinLeft a (t := 1 / 2)
        (by norm_num [jordanHalfSpectrum, jordanHalfFusion])
        (h0h x hx y hy)
    · rw [spin_comm x y]
      exact eigenspace_le_sum spinLeft a (t := 1 / 2)
        (by norm_num [jordanHalfSpectrum, jordanHalfFusion])
        (h1h y hy x hx)
    · rw [spin_comm x y]
      exact eigenspace_le_sum spinLeft a (t := 1 / 2)
        (by norm_num [jordanHalfSpectrum, jordanHalfFusion])
        (h0h y hy x hx)
    · exact (sup_le
        (eigenspace_le_sum spinLeft a (t := 1) (by norm_num [jordanHalfSpectrum, jordanHalfFusion]))
        (eigenspace_le_sum spinLeft a (t := 0) (by norm_num [jordanHalfSpectrum, jordanHalfFusion])))
        (hhh x hx y hy)

private theorem spin_simple : AxialSimplicity.IsSimple (spinLeft (n := Fin 4)) := by
  constructor
  · refine ⟨(1, 0), (1, 0), ?_⟩
    simp [spinLeft_apply]
  · intro I hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨x, hx, hx0⟩ := I.ne_bot_iff.mp hbot
    have from_scalar (c : ℚ) (hc : c ≠ 0) (h : ((c, 0) : J (Fin 4)) ∈ I) :
        ((1, 0) : J (Fin 4)) ∈ I := by
      simpa [smul_eq_mul, hc] using I.smul_mem c⁻¹ h
    have hunit : ((1, 0) : J (Fin 4)) ∈ I := by
      by_cases hu : x.2 = 0
      · apply from_scalar x.1
        · intro hc
          exact hx0 (Prod.ext hc hu)
        · simpa only [← hu] using hx
      obtain ⟨i, hi⟩ : ∃ i, x.2 i ≠ 0 := by
        by_contra! h
        exact hu (funext h)
      let j : Fin 4 := if i = 0 then 1 else 0
      have hji : j ≠ i := by
        by_cases h : i = 0 <;> simp [j, h, Ne.symm]
      let u : J (Fin 4) := (0, coord j)
      let v : J (Fin 4) := (0, coord i)
      let w : Fin 4 → ℚ := (skewPair (coord j) (coord i)).val *ᵥ x.2
      have hw : ((0, w) : J (Fin 4)) ∈ I := by
        rw [← spinBracket_apply u v x]
        change spinLeft u (spinLeft v x) - spinLeft v (spinLeft u x) ∈ I
        exact I.sub_mem (hI _ _ (hI _ _ hx)) (hI _ _ (hI _ _ hx))
      have hwj : w j = x.2 i := by
        change ((vecMulVec (coord j) (coord i) - vecMulVec (coord i) (coord j)) *ᵥ x.2) j = _
        simp [sub_mulVec, vecMulVec_mulVec, coord, Pi.single_apply, hji, Ne.symm hji]
      have hw0 : w ≠ 0 := fun h => hi (hwj ▸ congrFun h j)
      have hw2 : w ⬝ᵥ w ≠ 0 := fun h => hw0 (dotProduct_self_eq_zero.mp h)
      apply from_scalar (w ⬝ᵥ w) hw2
      simpa [spinLeft_apply] using hI (0, w) (0, w) hw
    apply top_unique
    intro x _
    simpa [spinLeft_apply] using hI x (1, 0) hunit

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  letI : LieAlgebra.IsSimple ℚ (selectedLie spinLeft (signedAxes : Set (J (Fin 4)))) :=
    h ℚ (J (Fin 4)) spinLeft jordanHalfSpectrum jordanHalfFusion signedAxes
      (by simp [jordanHalfSpectrum]) spin_comm spin_axis signedAxes_generate spin_simple
  let K := Orthogonal.so (Fin 3) ℚ
  let e : selectedLie spinLeft (signedAxes : Set (J (Fin 4))) ≃ₗ⁅ℚ⁆ K × K :=
    (signedAxesLieEquiv (n := Fin 4)).symm.trans OrthogonalLieStructure.soFourEquiv
  let p := (LieHom.snd ℚ K K).comp e.toLieHom
  let r : K := skewPair (coord (0 : Fin 3)) (coord 1)
  have hr : r ≠ 0 := by
    intro hzero
    have h01 := congrArg (fun M : K => M.val 0 1) hzero
    norm_num [r, skewPair, coord, vecMulVec_apply, Pi.single_apply] at h01
  rcases IsSimple.eq_bot_or_eq_top p.ker with hbot | htop
  · have hx : e.symm (r, 0) ∈ p.ker := LieHom.mem_ker.mpr (by simp [p])
    rw [hbot, LieSubmodule.mem_bot] at hx
    have he := congrArg (fun a => (e a).1) hx
    exact hr (by simpa using he)
  · have hx : e.symm (0, r) ∈ p.ker := htop.symm ▸ LieSubmodule.mem_top _
    have he := LieHom.mem_ker.mp hx
    exact hr (by simpa [p] using he)
