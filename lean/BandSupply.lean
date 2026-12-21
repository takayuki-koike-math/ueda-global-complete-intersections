import BandAtlas
import HorizontalEstimate

/-! # Uniform tube size and the horizontal supply from fixed holomorphic data -/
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
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [T2Space Y] {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

variable [Fintype J] [SecondCountableTopology X]
    [MeasurableSpace Y] [BorelSpace Y]
    {hi gx} {gy : Fundamental.Metric by'} {V : Submodule ℂ (Space gy)}
    {lift : V →ₗ[ℂ] HolOne bx} {E : Equations bx by' i F}
    {C : NormalCover hi gx by'} {P : Panels C gy}
    {s : ∀ n, F.Example n} {b : J → ℕ → ℂ} {k : ℕ}
    {η : ℕ → Space gy} {L : OrthogonalLimit V η}
    {T : ∀ n, Turns s (n+k)}
    (D : ∀ p : Y, Prepared hi gx gy lift E p)

namespace Prepared
variable {t : ℝ} {ht : 0 < t} {hr : t < P.radius}

variable (P b L T)
include D in
theorem supply
    (eq : ∀ n, η (L.φ n) = restrictForms gy (KahlerOne.sections i bx by') (lift (L.parameter n)) +
      L.b (L.φ n))
    (hd : ∀ n, ∃ d : Potential O, Potential.Differential gy (η n) d ∧ (T n).p = d.p) :
    Supply b P L lift T := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let M := metricTube hi gx by'
  let U := interior {x | useful (P := P) (L := L) (b := b) (T := T) (D := D) x}
  have hU : range (i.val.base : Y → X) ⊆ U := by
    rintro _ ⟨p,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (near (P := P) (L := L) (b := b) (T := T) (D := D) p)
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, M.radius x ≤ t → x ∈ U := by
    by_cases h : (Uᶜ).Nonempty
    · obtain ⟨x,hx,hm⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMinOn h
        M.radius_continuous.continuousOn
      have hp := M.positive (fun e => hx (hU e))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with t hh y hy
      by_contra he
      exact hh.not_ge ((hm (show y ∈ Uᶜ from he)).trans hy)
    · exact Eventually.of_forall fun _ x _ => by_contra fun hn => h ⟨x,hn⟩
  filter_upwards [ha] with t ht'
  intro ht hr
  have H (x) (hx : x ∈ (P.innerTube ht hr).Ω) :
      useful (P := P) (L := L) (b := b) (T := T) (D := D) x :=
    interior_subset (ht' x (sub_nonneg.mp hx))
  let A := sequence D b eq hd (P := P) (ht := ht) (hr := hr) (fun x hx => (H x hx).1)
  refine ⟨A,?_⟩
  intro Z x hx
  obtain ⟨p,hp⟩ := (H x hx).2
  exact hp A Z (Eventually.of_forall fun _ => ⟨mem_univ _,p,rfl,rfl,rfl⟩)

end Prepared

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Prepared.supply
