import Lemma43
import Lemma44
import AnnsDolbeaultExact
import RegularEstimate

/-! # Proposition 4.1: from the closed embedding to the conditional estimate. -/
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

variable {H B E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [AddCommGroup B] [Module ℂ B] {V : Submodule ℂ H}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

/-- The rank-one presentation recovered from the actual vanishing ideal. -/
def idealLine (hi : ClosedEmbedding.Presentation i) (hx : AX.Pure (q+1+1))
    (hy : A.Pure (q+1)) : HolBundle.Object AX 1 :=
  Gluing.ofModule (A := AX) (rank_one hi hx hy)

def idealLineIso (hi : ClosedEmbedding.Presentation i) (hx : AX.Pure (q+1+1))
    (hy : A.Pure (q+1)) : IdealSequence.sheaf i ≅ (idealLine hi hx hy).sheaf :=
  Gluing.sectionIso (A := AX) (rank_one hi hx hy)

/-- Here d=q+1. The direct image, residue sequence and trace comparison
are still geometric inputs. The vanishing groups, duality pairings and
initial closed representative are constructed, not assumed. -/
theorem uniform_of_embedding
    (conn : ∀ j, IsConnected (U j : Set Y))
    (restrict : Cech.Class X Torus →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    (gy : Fundamental.Metric by') (hy : gy.Kahler)
    (r : HodgeRestriction B H (H1 AX) (H1 A) V)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.FormCharts AX r.forms.toAddMonoidHom C)
    (c : Hs (IdealSequence.direct i) 1 → H1 A)
    (hc : ∀ x, c (Sheaf.H.map (restriction i) 1 x) = r.classes x)
    (restrictR : Cech.Class X ℝ → Cech.Class Y ℝ)
    (natural : ∀ x, r.classes (realEquiv gx hx x) = realEquiv gy hy (restrictR x))
    (hturn : ∀ x, restrict (onClass X turn x) = onClass Y turn (restrictR x))
    {L : Serre.Coefficients AX} {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ L}
    {z : ι ≫ p = 0} (hs : (ShortComplex.mk ι p z).ShortExact)
    (e : Serre.Group AX L q ≃ₗ[ℂ] Serre.Group A (canonical by') q)
    (trace : ∀ y x, pairing gx (Nat.add_comm 1 (q+1))
        (ResidueCohomology.boundary hs q (e.symm y)) x =
      pairing gy (Nat.add_comm 1 q) y (r.classes x))
    (D : EllipticFamily V E (Serre.Group AX (pole i bx) (q+1)))
    (R : DolbeaultRead (D.C 0) (idealLine hi bx by') (q+1+1) q)
    (charts : F.RegularizedRealization (HodgeGauge.gauge (realEquiv gy hy) r) r
      (ResidueCohomology.ofSequence gx gy r.classes hs e trace) D
      (fun ξ => R.prev.symm (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val)) :
    F.Uniform := by
  have hw := (F.lemma43 restrict noExt r a hi by' gx c hc).2.2.2
  exact F.uniform_of_regular conn (realEquiv gx hx) (realEquiv gy hy) restrict noExt r
    (ResidueCohomology.ofSequence gx gy r.classes hs e trace) restrictR natural hturn D hw
    _ (R.closed (idealLineIso hi bx by') bx) charts

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.idealLineIso
#print axioms KT3.LaurentFamily.uniform_of_embedding
