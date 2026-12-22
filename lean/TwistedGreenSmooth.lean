import TwistedElliptic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # §4.2. Smooth dependence of the twisted Laplacian on the flat parameter

The left variation of the mixed operator is conjugate-linear and the
right variation is complex-linear. Both are smooth over the reals.
-/

namespace KT3
open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section
variable {E F Z V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup Z] [Module ℂ Z]

namespace FlatTwist
variable {D : DolbeaultComplex E F Z}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {U W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (A : FlatTwist D V)
    (inc : F →ₗ[ℂ] U) (out : F →ₗ[ℂ] W) (dense : DenseRange inc)
    (L : V → V → U →L[ℂ] W)
    (hL : ∀ a b x, L a b (inc x) = out (A.mixed a b x))

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem agree_sobolev (p q : U →L[ℂ] W) (d : DenseRange inc)
    (h : ∀ x, p (inc x) = q (inc x)) : p = q :=
  ContinuousLinearMap.ext fun x => d.induction_on x (isClosed_eq p.continuous q.continuous) h

include hL dense in
private theorem smooth_mixed : ContDiff ℝ ∞ (fun a => L a a) := by
  have hl (b : V) : ContDiff ℝ ∞ (fun a => L a b) := by
    let l : V →ₗ⋆[ℂ] U →L[ℂ] W :=
      { toFun := fun a => L 0 b - L a b
        map_add' := by
          intro a c
          apply agree_sobolev inc _ _ dense
          intro x
          simp only [add_apply,sub_apply,hL,
            ← map_sub,A.mixed_left,map_add,LinearMap.add_apply]
          abel
        map_smul' := by
          intro c a
          apply agree_sobolev inc _ _ dense
          intro x
          simp only [sub_apply,smul_apply,hL,
            ← map_sub,A.mixed_left,A.w.map_smulₛₗ,A.v.map_smulₛₗ,LinearMap.smul_apply,
            map_smul,← smul_add] }
    have hl' : ContDiff ℝ ∞ (fun a => L 0 b - L a b) := by
      change ContDiff ℝ ∞ l
      let e := Module.finBasis ℂ V
      have he (a : V) : l a = ∑ i, (starRingEnd ℂ) (e.coord i a) • l (e i) := by
        calc
          l a = l (∑ i, (e.repr a) i • e i) := by rw [e.sum_repr]
          _ = _ := by simp only [map_sum,l.map_smulₛₗ,Module.Basis.coord_apply]
      rw [show ⇑l = _ from funext he]
      exact ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp
        ((e.coord i).toContinuousLinearMap.restrictScalars ℝ).contDiff).smul contDiff_const
    have ht : ContDiff ℝ ∞ (fun a => L 0 b - (L 0 b - L a b)) := contDiff_const.sub hl'
    simpa only [sub_sub_cancel] using ht
  let r (a : V) : V →ₗ[ℂ] U →L[ℂ] W :=
    { toFun := fun b => L a 0 - L a b
      map_add' := by
        intro b c
        apply agree_sobolev inc _ _ dense
        intro x
        simp only [add_apply,sub_apply,hL,
          ← map_sub,A.mixed_right,map_add,LinearMap.add_apply]
        abel
      map_smul' := by
        intro c b
        apply agree_sobolev inc _ _ dense
        intro x
        simp only [sub_apply,smul_apply,hL,
          ← map_sub,A.mixed_right,map_smul,LinearMap.smul_apply,← smul_add,RingHom.id_apply] }
  let e := Module.finBasis ℂ V
  have he (a : V) : L a a = L a 0 - ∑ i, e.coord i a • (L a 0 - L a (e i)) := by
    have h : r a a = ∑ i, e.coord i a • r a (e i) := by
      calc
        r a a = r a (∑ i, (e.repr a) i • e i) := by rw [e.sum_repr]
        _ = _ := by simp only [map_sum,map_smul,Module.Basis.coord_apply]
    change L a a = L a 0 - ∑ i, e.coord i a • r a (e i)
    rw [← h]
    exact (sub_sub_cancel _ _).symm
  rw [funext he]
  exact (hl 0).sub (ContDiff.sum fun i _ =>
    ((e.coord i).toContinuousLinearMap.restrictScalars ℝ).contDiff.smul ((hl 0).sub (hl (e i))))


end FlatTwist
end

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {V : Submodule ℂ H} {E Z : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    {D : DolbeaultComplex E C.compatible Z}
    {A : FlatTwist D V} (R : TwistedFrames C A)

omit [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] in
theorem TwistedFrames.smooth_sobolev (k : ℕ) :
    ContDiff ℝ ∞ (fun a => C.differentialSobolev P (R.pde a a) k) :=
  A.smooth_mixed (C.sobolevInclusion P (k+2)) (C.sobolevInclusion P k)
    (C.sobolevInclusion_dense P (k+2))
    (fun a b => C.differentialSobolev P (R.pde a b) k)
    (fun a b x => C.differentialSobolev_inclusion P (R.pde a b) k x)

end
end KT3

#print axioms KT3.TwistedFrames.smooth_sobolev
