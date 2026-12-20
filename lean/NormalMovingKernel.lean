module

public import NormalPlane

/-! # Smooth orthonormal pairs in moving kernels of dimension two -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace MovingKernel

private theorem choose_pair {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : InnerProductSpace.Core ℝ V) (h : Module.finrank ℝ V = 2) :
    ∃ u v : V, b.inner u u = 1 ∧ b.inner v v = 1 ∧ b.inner u v = 0 := by
  let : InnerProductSpace.Core ℝ V := b
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr h)
  refine ⟨e 0,e 1,?_,?_,e.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)⟩
  · change inner ℝ (e 0) (e 0) = 1
    rw [real_inner_self_eq_norm_sq,e.orthonormal.1,one_pow]
  · change inner ℝ (e 1) (e 1) = 1
    rw [real_inner_self_eq_norm_sq,e.orthonormal.1,one_pow]

variable {B : F → E →L[ℝ] E →L[ℝ] ℝ} {C : F → E →L[ℝ] Dual F}
    {A : F → F →L[ℝ] E} {p : F}

@[instance_reducible] private def core (S : Submodule ℝ E) (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, Q v w = Q w v) (hp : ∀ v, v ≠ 0 → 0 < Q v v) :
    InnerProductSpace.Core ℝ S where
  inner v w := Q v.val w.val
  conj_inner_symm v w := hs w.val v.val
  re_inner_nonneg v := by
    change 0 ≤ Q v.val v.val
    by_cases hv : v.val = 0
    · simp [hv]
    exact (hp _ hv).le
  add_left x y z := by simp
  smul_left x y c := by simp
  definite x hx := by
    apply Subtype.ext
    by_contra hn
    exact (hp _ hn).ne' hx

private theorem normalize {u : F → E}
    (hB : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ B x)
    (hu : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ u x ∧ C x (u x) = 0)
    (h₁ : B p (u p) (u p) = 1) :
    ∃ v : F → E, v p = u p ∧ (∀ x, ∃ c : ℝ, v x = c • u x) ∧
      ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ v x ∧ C x (v x) = 0 ∧ B x (v x) (v x) = 1 := by
  let R := fun x => B x (u x) (u x)
  have hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ R x := by
    filter_upwards [hB,hu] with x hb hx
    exact (hb.clm_apply hx.1).clm_apply hx.1
  have hp : ∀ᶠ x in 𝓝 p, 0 < R x :=
    hs.self_of_nhds.continuousAt.eventually (lt_mem_nhds (show 0 < R p by simp [R,h₁]))
  refine ⟨fun x => (Real.sqrt (R x))⁻¹ • u x,by simp [R,h₁],fun _ => ⟨_,rfl⟩,?_⟩
  filter_upwards [hu,hs,hp] with x hx hr h
  refine ⟨((hr.sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne').smul hx.1,?_,?_⟩
  · rw [map_smul,hx.2,smul_zero]
  · simp only [map_smul,smul_apply,smul_eq_mul]
    change (Real.sqrt (R x))⁻¹ * ((Real.sqrt (R x))⁻¹ * R x) = 1
    rw [← mul_assoc,← mul_inv,← sq,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

variable [FiniteDimensional ℝ F]

private theorem extend (hA : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ A x)
    (hC : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ C x)
    (hi : ((C p).comp (A p)).IsInvertible) (v : E) (hv : C p v = 0) :
    ∃ u : F → E, u p = v ∧ ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ u x ∧ C x (u x) = 0 := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let D := fun x => (C x).comp (A x)
  have hD : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ D x := by
    filter_upwards [hA,hC] with x ha hc
    exact hc.clm_comp ha
  have hI : ∀ᶠ x in 𝓝 p, (D x).IsInvertible :=
    hD.self_of_nhds.continuousAt.eventually hi.eventually_nhds
  refine ⟨fun x => v - A x ((D x).inverse (C x v)),by simp [hv],?_⟩
  filter_upwards [hA,hC,hD,hI] with x ha hc hd hin
  refine ⟨contDiffAt_const.sub (ha.clm_apply ((hin.contDiffAt_map_inverse.comp x hd).clm_apply
    (hc.clm_apply contDiffAt_const))),?_⟩
  rw [map_sub,sub_eq_zero]
  change C x v = D x ((D x).inverse (C x v))
  obtain ⟨e,he⟩ := hin
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact (e.apply_symm_apply _).symm


variable [FiniteDimensional ℝ E]

/-- At a regular point, choose two smooth orthonormal sections of a rank-two kernel.
The right inverse of the moving constraint is obtained from the auxiliary map A. -/
theorem pair (hA : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ A x)
    (hC : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ C x)
    (hB : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ B x)
    (hin : Injective ((C p).comp (A p)))
    (hs : ∀ v w, B p v w = B p w v) (hp : ∀ v, v ≠ 0 → 0 < B p v v)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) :
    ∃ u v : F → E, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ u x ∧ ContDiffAt ℝ ∞ v x ∧
      C x (u x) = 0 ∧ C x (v x) = 0 ∧
      B x (u x) (u x) = 1 ∧ B x (v x) (v x) = 1 ∧ B x (u x) (v x) = 0 := by
  let e : Dual F ≃ₗ[ℝ] Module.Dual ℝ F := LinearMap.toContinuousLinearMap.symm
  have hd : Module.finrank ℝ (Dual F) = Module.finrank ℝ F :=
    e.finrank_eq.trans Subspace.dual_finrank_eq
  have hi : ((C p).comp (A p)).IsInvertible := by
    have hb : Bijective ((C p).comp (A p)).toLinearMap :=
      ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).mp hin⟩
    exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩
  have hc : Surjective (C p).toLinearMap := by
    intro w
    obtain ⟨v,hv⟩ := hi.surjective w
    exact ⟨A p v,hv⟩
  have hk : Module.finrank ℝ ((C p).toLinearMap.ker) = 2 := by
    have h := (C p).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hc,finrank_top,hd,hdim] at h
    exact Nat.add_left_cancel h
  obtain ⟨a,b,ha,hb,hab⟩ := choose_pair (core _ (B p) hs hp) hk
  obtain ⟨u₀,hu₀,hu⟩ := extend hA hC hi a.val (LinearMap.mem_ker.mp a.property)
  obtain ⟨v₀,hv₀,hv⟩ := extend hA hC hi b.val (LinearMap.mem_ker.mp b.property)
  obtain ⟨u,hup,_,hu'⟩ := normalize hB hu (by rw [hu₀]; exact ha)
  let w := fun x => v₀ x - B x (u x) (v₀ x) • u x
  have hwp : w p = b.val := by
    change B p a.val b.val = 0 at hab
    simp [w,hup,hu₀,hv₀,hab]
  have hw : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ w x ∧ C x (w x) = 0 := by
    filter_upwards [hB,hu',hv] with x hbx hux hvx
    refine ⟨hvx.1.sub (((hbx.clm_apply hux.1).clm_apply hvx.1).smul hux.1),?_⟩
    simp [w,hvx.2,hux.2.1]
  obtain ⟨v,_,hv',hv''⟩ := normalize hB hw (by rw [hwp]; exact hb)
  refine ⟨u,v,?_⟩
  filter_upwards [hu',hv''] with x hu₁ hv₁
  refine ⟨hu₁.1,hv₁.1,hu₁.2.1,hv₁.2.1,hu₁.2.2,hv₁.2.2,?_⟩
  obtain ⟨c,hc'⟩ := hv' x
  simp [hc',w,hu₁.2.2]

end MovingKernel
end ANNS.NormalTube
#print axioms ANNS.NormalTube.MovingKernel.pair