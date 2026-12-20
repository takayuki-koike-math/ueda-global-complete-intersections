import IdealRank
import VanishingIdeal
import ANNS.ChapterIII.AdjunctionParameter
import ANNS.ChapterIII.LiftedParameters
import ANNS.ChapterIII.TransportModeledAt

/-! # A defining equation of a smooth hypersurface is nonstationary

In a (d+1)-dimensional chart we choose a single tangent vector annihilating
all d lifted local parameters. Its first-order jet cannot annihilate the
remaining generator of the maximal ideal. This generalizes the surface
argument of ANNS Chapter III, AdjunctionParameter, including d = 0.
-/
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open AnalyticGeometry Atlas KodairaEmbedding IsLocalRing
open AnalyticGeometry.Adjunction (nativeGrad jet_value tangent_zero)
open QuotientCoherence (germAt)
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6400

namespace KT3.IdealSequence
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {x : X} {i : A.object ⟶ AX.object}

theorem tangent_jet_linear (z : LocalRing AX.object x) :
    ∃ L : H (AX.chart x).dim →ₗ[ℂ] ℂ, ∀ v,
      (tangentJet (tangentCurve AX x v) z).snd = L v := by
  obtain ⟨U,hx,f,rfl⟩ := AX.object.space.presheaf.exists_germ_eq z
  let r : AX.Ring U := f
  exact ⟨(nativeGrad AX x (Atlas.extend r)).toLinearMap, fun v =>
    jet_value v hx r (Atlas.extend_good r hx) (fun y => (Atlas.extend_eq r y).symm)⟩

theorem annihilates_germs (bx : AX.Pure (d+1)) (t : Fin d → LocalRing AX.object x) :
    ∃ v : H (AX.chart x).dim, v ≠ 0 ∧
      ∀ j, (tangentJet (tangentCurve AX x v) (t j)).snd = 0 := by
  choose L hL using fun j => tangent_jet_linear (AX := AX) (x := x) (t j)
  let T := LinearMap.pi L
  have hn : ¬ Injective T := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective h
    have e : (AX.chart x).dim = d+1 := bx x
    simp [H,e] at hdim
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hn)
  exact ⟨v,hne, fun j => (hL j v).trans (congrFun (LinearMap.mem_ker.mp hv) j)⟩

theorem parameter_grad (bx : AX.Pure (d+1)) {U : Opens X} (hx : x ∈ U) (r : AX.Ring U)
    (t : Fin d → LocalRing AX.object x)
    (he : maximalIdeal (LocalRing AX.object x) =
      Ideal.span (range t) ⊔ Ideal.span {germAt AX.object hx r}) :
    Adjunction.grad bx x (Atlas.extend r) x ≠ 0 := by
  intro hz
  have hgrad : nativeGrad AX x (Atlas.extend r) = 0 := by
    let Q (c : Chart X) := fderiv ℂ (Atlas.extend r ∘ c.e.symm) (c.e x) = 0
    change Q (AX.chart x)
    rw [← bx.recenter]
    exact hz
  obtain ⟨v,hv,hz'⟩ := annihilates_germs bx t
  apply hv
  apply tangent_zero v
  let c := tangentCurve AX x v
  have hk (z : LocalRing AX.object x) (hm : z ∈ maximalIdeal (LocalRing AX.object x))
      (hd : (tangentJet c z).snd = 0) : z ∈ RingHom.ker (tangentJet c) :=
    RingHom.mem_ker.mpr (TrivSqZeroExt.ext
      ((tangent_first c z).trans ((AX.object.germValue_eq_zero x z).mpr hm)) hd)
  rw [he]
  refine sup_le (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨j,rfl⟩
    apply hk _ _ (hz' j)
    rw [he]
    exact Ideal.mem_sup_left (Ideal.subset_span (mem_range_self j))
  · rw [Ideal.span_singleton_le_iff_mem]
    apply hk
    · rw [he]
      exact Ideal.mem_sup_right (Ideal.subset_span (mem_singleton _))
    · rw [jet_value v hx r (Atlas.extend_good r hx) (fun y => (Atlas.extend_eq r y).symm),
        hgrad]
      rfl

theorem lifted_parameters (hi : ClosedEmbedding.Presentation i) (by' : A.Pure d) (y : Y) :
    ∃ t : Fin d → LocalRing AX.object (i.val.base y),
      maximalIdeal (LocalRing AX.object (i.val.base y)) =
        Ideal.span (range t) ⊔ (defining i).atPoint (i.val.base y) := by
  let p : (defining i).base := (imageIso hi).hom.val.base y
  have hp : p.val = i.val.base y :=
    congrArg (fun f : A.object ⟶ AX.object => f.val.base y) (imageIso_comp hi)
  have hm : ModeledAt (defining i).object p d :=
    (A.pure_iff.mpr by' y).ofIsoAt (imageIso hi) rfl
  rw [← hp]
  exact Jacobian.lifts (defining i) p hm

theorem equation_grad (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (d+1)) (by' : A.Pure d) (y : Y)
    {U : Opens X} (hx : i.val.base y ∈ U) (r : AX.Ring U)
    (he : (defining i).atPoint (i.val.base y) =
      Ideal.span {QuotientCoherence.germAt AX.object hx r}) :
    Adjunction.grad bx (i.val.base y) (Atlas.extend r) (i.val.base y) ≠ 0 := by
  obtain ⟨t,ht⟩ := lifted_parameters hi by' y
  rw [he] at ht
  exact parameter_grad bx hx r t ht

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.annihilates_germs
#print axioms KT3.IdealSequence.parameter_grad
#print axioms KT3.IdealSequence.lifted_parameters
#print axioms KT3.IdealSequence.equation_grad
