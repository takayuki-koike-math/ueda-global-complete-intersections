import KahlerEstimate

/-! # Lemmas 4.3–4.4 with the same embedding and the same residue map. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


theorem vanishings_and_segment
    (hi : ClosedEmbedding.Presentation i)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g,
      pullUnit i g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    (gy : Fundamental.Metric by') (hy : gy.Kahler)
    (res : HolOne bx →ₗ[ℂ] HolOne by')
    (compat : ∀ u, holLinear i (conjugate gx hx u) = conjugate gy hy (res u))
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' res C)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (frames : ResidueStalks.HasFrames ι p)
    : Function.Injective res ∧
      Function.Injective (holLinear i) ∧
      Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1) ∧
      Subsingleton (Serre.Group AX (pole i bx) (q+1)) ∧
      Function.Exact ((ImageComparison.onCanonical hi by' q).toLinearMap.comp (ResidueCohomology.induced p q))
        ((ResidueCohomology.boundary (ResidueStalks.short hi frames) q).comp (ImageComparison.onCanonical hi by' q).symm.toLinearMap) ∧
      Function.Surjective
        ((ResidueCohomology.boundary (ResidueStalks.short hi frames) q).comp (ImageComparison.onCanonical hi by' q).symm.toLinearMap) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := F.lemma43 (pullUnit i) noExt
    (KahlerOne.square i gx hx gy hy res compat) (a.toFormCharts gx hx gy)
    hi by' gx (compareDirect i) (compare_restrict i)
  exact ⟨fun _ _ h => h₁ (congrArg (holomorphic gy).symm h),h₂,h₃,h₄,
    ResidueCohomology.residue_segment (ResidueStalks.short hi frames) (ImageComparison.onCanonical hi by' q) h₄⟩

/- A global closed representative in K_X(Y) and the normalized integral
for all pairs of representatives on Y in the ANNS order. -/
omit [PreconnectedSpace X] [ConnectedSpace Y] in
theorem normalized_classes
    (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    (gy : Fundamental.Metric by') (hy : gy.Kahler)
    (res : HolOne bx →ₗ[ℂ] HolOne by')
    (compat : ∀ u, holLinear i (conjugate gx hx u) = conjugate gy hy (res u))
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (frames : ResidueStalks.HasFrames ι p)
    (trace : ∀ y x, pairing gx (Nat.add_comm 1 (q+1))
        (ResidueCohomology.boundary (ResidueStalks.short hi frames) q ((ImageComparison.onCanonical hi by' q).symm y)) x =
      pairing gy (Nat.add_comm 1 q) y (holLinear i x))
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy res)ᗮ) (hu : ‖v‖ = 1) :
    ∃ ξ : Serre.Group AX (pole i bx) q,
      (∃ Ξ, CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ) ∧
      (∃ u, antiClass by' u = hodge gy hy v) ∧
      (∃ θ, CanonicalDual.project (iso A) by' q θ = (ImageComparison.onCanonical hi by' q) (ResidueCohomology.induced p q ξ)) ∧
      ∀ u θ, antiClass by' u = hodge gy hy v →
        CanonicalDual.project (iso A) by' q θ = (ImageComparison.onCanonical hi by' q) (ResidueCohomology.induced p q ξ) →
        Serre.integral (E := line A) gy u.val θ.val = 1 := by
  have := KahlerOne.finite gy
  obtain ⟨ξ,hξ⟩ := ResidueCohomology.lemma44 gx gy
    (KahlerOne.square i gx hx gy hy res compat) (ResidueStalks.short hi frames) (ImageComparison.onCanonical hi by' q) trace hv hu
  exact ⟨ξ,CanonicalDual.onto (idealLineIso hi bx by') bx q ξ,hξ⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.vanishings_and_segment
#print axioms KT3.LaurentFamily.normalized_classes
