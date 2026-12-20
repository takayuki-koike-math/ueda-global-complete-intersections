import ExteriorNormalizedCharts
import ExteriorStandardFrames

/-! # Reading a local polar quotient in the actual chart transition

The change of coordinates is the composition of the two chart maps on
their common open domain. On the interior, it suffices to know that these
changes are smooth, have the stated differential and volume Jacobian,
and that the ideal inclusion acts in the corresponding normalized frame.
-/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


open ANNS.ChapterIII.ComplexTangent

namespace ReadingFrames
variable {hi gx gy S} {C : Charts gx gy Ω P t} {j : C.F.C.Index} {z : C.F.E}
    (F : ReadingFrames hi bx by' ((C.F.C.chart j).symm z))
    (L : C.F.E ≃L[ℝ] H F.c.val.dim)

def coord : C.F.E → H F.c.val.dim := F.c.val.e ∘ (C.F.C.chart j).symm

def domain : Set C.F.E :=
  (C.F.C.chart j).target ∩ (C.F.C.chart j).symm ⁻¹' (F.c.val.base : Set X)

def display : DisplayRead (line AX) C.F.E ((C.F.C.chart j).symm z) :=
  ⟨F.c,F.base,L⟩

def toRead (hz : z ∈ (C.F.C.chart j).target)
    (hs : ContDiffOn ℝ ∞ F.coord F.domain)
    (hd : fderiv ℝ F.coord z = L.toContinuousLinearMap)
    (hf : DisplayRead.Chart.Inclusion (F.display L) S.incl F.e F.h (eqn F.r)) :
    PolarRead hi gx gy S C j z where
  D := F.display L
  J := {
    φ := F.coord
    T := F.domain
    openT := (C.F.C.chart j).symm.isOpen_inter_preimage F.c.val.base.isOpen
    center := ⟨hz,F.base⟩
    smooth := hs
    into := fun _ h => F.c.val.to_domain h.2
    value := rfl
    linear := hd }
  U := F.U
  e := F.e
  h := F.h
  r := F.r
  unitary := F.unitary
  incl := hf
  chart := Set.inter_subset_left
  base := fun _ h => h.2
  change := fun _ _ => rfl

omit [T2Space Y] in
theorem normalized_toRead (hz : z ∈ (C.F.C.chart j).target)
    (hs : ContDiffOn ℝ ∞ F.coord F.domain)
    (hd : fderiv ℝ F.coord z = L.toContinuousLinearMap)
    (hf : DisplayRead.Chart.Inclusion (F.display L) S.incl F.e F.h (eqn F.r)) :
    (F.toRead L hz hs hd hf).Normalized := F.normalized

end ReadingFrames

/-- In an integration chart the comparison concerns arbitrary tangent
arguments and input forms. It does not involve the chosen representatives. -/
def ChartComparison (C : Charts gx gy Ω P t) : Prop :=
  ∀ x ∈ Ω, (C.F.C.chart (C.a x)).symm (C.z x) = x ∧
    C.z x ∈ (C.F.C.chart (C.a x)).target ∧
    ∀ F : ReadingFrames hi bx by' ((C.F.C.chart (C.a x)).symm (C.z x)),
      ContDiffOn ℝ ∞ F.coord F.domain ∧
      ∃ L : C.F.E ≃L[ℝ] H F.c.val.dim,
        fderiv ℝ F.coord (C.z x) = L.toContinuousLinearMap ∧
        C.jac x = (F.display L).jac gx ∧
        DisplayRead.Chart.Inclusion (F.display L) S.incl F.e F.h (eqn F.r)

variable {hi gx gy S} {C : Charts gx gy Ω P t}

omit [T2Space Y] in
theorem ChartComparison.interior (H : ChartComparison hi gx gy S C) :
    ReadsInterior hi gx gy S C := by
  intro x hx
  obtain ⟨he,hz,h⟩ := H x hx
  obtain ⟨F⟩ := ReadingFrames.exists_at hi bx by' ((C.F.C.chart (C.a x)).symm (C.z x))
  obtain ⟨hs,L,hd,hj,hf⟩ := h F
  exact ⟨F.toRead L hz hs hd hf,F.normalized_toRead L hz hs hd hf,he,hj⟩

omit [T2Space Y] in
theorem ChartComparison.primitive (H : ChartComparison hi gx gy S C)
    (ho : Ω ⊆ (Set.range i.val.base)ᶜ) (hf : ReadsFaces hi gx gy S u a C) :
    Nonempty (KahlerPrimitive hi gx gy S u a C) :=
  H.interior.primitive u a ho hf

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.ReadingFrames.normalized_toRead
#print axioms KT3.SerreRestriction.ChartComparison.interior
#print axioms KT3.SerreRestriction.ChartComparison.primitive
