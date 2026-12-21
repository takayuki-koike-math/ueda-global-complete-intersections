import BandFrame
import AxisLocalCover

/-! # Gluing an entire family on a single neighborhood of the divisor -/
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

def covers (x : X) : Prop := ∃ p : Y, x ∈ (D p).B.region

def sequence (b : J → ℕ → ℂ)
    (eq : ∀ n, η (L.φ n) = restrictForms gy (KahlerOne.sections i bx by') (lift (L.parameter n)) +
      L.b (L.φ n))
    (hd : ∀ n, ∃ d : Potential O, Potential.Differential gy (η n) d ∧ (T n).p = d.p)
    (hc : ∀ x ∈ (P.innerTube ht hr).Ω, covers D x) :
    RawSequence (b := b) P ht hr L lift T where
  S := univ
  large := univ_mem
  data n _ :=
    { I := Y
      support := Finset.univ
      χ := χ hi E
      base := E.base
      eqn := E.w
      ε := fun p => (D p).ε s b (L.φ n+k) (L.b (L.φ n)) (L.parameter n)
      patch := fun p => (D p).patch s b (L.φ n+k) (L.b (L.φ n)) (L.parameter n)
      cover := by
        intro x hx
        obtain ⟨p,hp⟩ := hc x hx
        exact ⟨p,((D p).B.chart hp).1,x,hp,rfl⟩
      window := by
        intro p p' l x h h'
        obtain ⟨d,hd',he⟩ := hd (L.φ n)
        exact window_of_geometry _ _ _ (eq n) hd' he
          (geometric_of_cylinders _ _ ((D p).cylindrical _ _ _ _ _)
            ((D p').cylindrical _ _ _ _ _) h h') }

variable (b P L T)

def useful (x : X) : Prop :=
  covers D x ∧ ∃ p : Y, ∀ {t : ℝ} {ht : 0 < t} {hr : t < P.radius}
    (A : RawSequence (b := b) P ht hr L lift T) (Z : Alignment s b k T),
      (A.normalize Z).stable (D p).C.j₀ (D p).C.R (D p).data →
      Nonempty ((A.normalize Z).Window x)

theorem near (p : Y) : ∀ᶠ x in 𝓝 (i.val.base p), useful P b L T D x := by
  let B := D p
  have h := RawSequence.window_at_axis (P := P) (L := L) (lift := lift) (b := b) (T := T)
    B.C.j₀ B.C.R B.data B.C.mem.1 B.B.origin B.C.active B.shared B.transverse B.vanishes
  filter_upwards [B.B.open_region.mem_nhds B.B.mem_origin,h] with x hx h'
  exact ⟨⟨p,hx⟩,p,h'⟩

end Prepared

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Prepared.sequence
#print axioms KT3.SerreRestriction.StepTwo.Prepared.near
