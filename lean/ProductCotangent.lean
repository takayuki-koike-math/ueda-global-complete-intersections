import ProductFamily
import KahlerPullback

/-! # Use the same charts in the restriction and the integral arguments -/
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

    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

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
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

open AnalyticGeometry.Adjunction
open Descent.Frame
variable {V W : Opens X} {x : X}

open Asymptotics

open KT3.Primitive
variable {n : ℕ} {N : Edges O Torus}

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

variable {cov : iSup O = ⊤} {V : J → Set Y}

theorem axis_derivative {j : J} {p : Y} (hp : p ∈ O j) :
    fderiv ℂ (P.z j ∘ (P.d j).symm) (P.d j p) = Slice.incl n 1 := by
  have he : P.z j ∘ (P.d j).symm =ᶠ[𝓝 (P.d j p)] ⇑(Slice.incl n 1) := by
    filter_upwards [((P.d j).tendsto_symm (P.sub j hp)).eventually ((O j).isOpen.eventually_mem hp),
      (P.d j).open_target.eventually_mem ((P.d j).map_source (P.sub j hp))] with z hz ht
    have h := P.center_coords hz
    rw [(P.d j).right_inv ht] at h
    exact h.symm
  exact he.fderiv_eq.trans (Slice.incl n 1).hasFDerivAt.fderiv

variable (P : ProductCover i O (q+1))
local notation "M" => H (q+1+1)
abbrev Reader (bx : AX.Pure (q+1+1)) :=
  J → ∀ x, (Tangent.cotangent bx).V x ≃ₗ[ℂ] (M →L[ℂ] ℂ)

def readAt (r : Reader (J := J) bx) (α₀ : HolOne bx) (j : J) (z : M) : M →L[ℂ] ℂ :=
  r j ((P.c j).symm z) (evaluateSection (Tangent.cotangent bx).data α₀ ((P.c j).symm z))

theorem read_at (r : Reader (J := J) bx) (α₀ : HolOne bx) {j : J} (hx : x ∈ P.W j) :
    P.readAt r α₀ j (P.c j x) = r j x (evaluateSection (Tangent.cotangent bx).data α₀ x) := by
  unfold readAt
  rw [(P.c j).left_inv (P.src j hx)]

/-- Local coordinate formulas for cotangent fibers. All coordinate domains
and the map on the divisor have already been determined. -/
structure FormRead (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) where
  read : Reader (J := J) bx
  transform : ∀ j k x, x ∈ P.W j → x ∈ P.W k → ∀ v,
    read j x v = (read k x v).comp (fderiv ℂ (P.change j k) (P.c j x))
  two : J → M → M → M → (Forms AX).Form ⊤ 2 0 →ₗ[ℂ] ℂ
  exterior : ∀ α₀ j x, x ∈ P.W j → AnalyticAt ℂ (P.readAt read α₀ j) (P.c j x) ∧ ∀ u v,
    fderiv ℂ (P.readAt read α₀ j) (P.c j x) u v - fderiv ℂ (P.readAt read α₀ j) (P.c j x) v u =
      two j (P.c j x) u v ((KahlerOne.metric AX).partialH ⊤ 1 0 (cycle bx α₀).val)
  pull : J → Y → HolOne by' →ₗ[ℂ] H (q+1) →L[ℂ] ℂ
  restrict : ∀ α₀ j p, p ∈ O j → ∀ u,
    P.readAt read α₀ j (P.z j p) (fderiv ℂ (P.z j ∘ (P.d j).symm) (P.d j p) u) =
      pull j p (KahlerOne.sections i bx by' α₀) u

variable {P}
namespace FormRead
variable (L : P.FormRead bx by')

theorem changes (α₀ : HolOne bx) : Primitive.FormChanges P.charts (P.readAt L.read α₀) := by
  rintro j k _ ⟨p,hp,rfl⟩
  have ht := (P.c j).tendsto_symm (P.inside hp.1)
  filter_upwards [ht.eventually ((P.W j).isOpen.eventually_mem ((P.trace j p).mpr hp.1)),
    ht.eventually ((P.W k).isOpen.eventually_mem ((P.trace k p).mpr hp.2)),
    (P.c j).open_target.eventually_mem ((P.c j).map_source (P.inside hp.1)),
    (P.change_at hp.1 hp.2).eventually_analyticAt] with z hj hk hz ha
  refine ⟨ha.differentiableAt,?_⟩
  have e := L.transform j k _ hj hk
    (evaluateSection (Tangent.cotangent bx).data α₀ ((P.c j).symm z))
  rw [(P.c j).right_inv hz,← P.read_at L.read α₀ hk] at e
  exact e

def build (hi : ClosedEmbedding.Presentation i) (hN : P.Normalized F.normal)
    {j : J} {p : Y} (hp : p ∈ O j) :
    F.CotangentCharts i bx by' (KahlerOne.sections i bx by') P.charts where
  coord := P.coordinates hN
  axis := P.chart_axis hi
  coeff := P.readAt L.read
  changes := L.changes
  readTwo := L.two
  formula := by
    rintro α₀ k _ ⟨y,hy,rfl⟩
    filter_upwards [((P.c k).tendsto_symm (P.inside hy)).eventually
      ((P.W k).isOpen.eventually_mem ((P.trace k y).mpr hy)),
      (P.c k).open_target.eventually_mem ((P.c k).map_source (P.inside hy))]
      with z hz ht
    have h := L.exterior α₀ k _ hz
    rw [(P.c k).right_inv ht] at h
    exact h
  readY := L.pull
  tangential := by
    intro α₀ k y hy u
    have h := L.restrict α₀ k y hy u
    rw [P.axis_derivative hy] at h
    exact h
  y₀ := p
  j₀ := j
  member := hp
  chart := P.c j
  continuous := (P.c j).continuousAt (P.inside hp)
  center := rfl
  readX := L.read j
  evaluation α₀ := ((P.W j).isOpen.eventually_mem ((P.trace j p).mpr hp)).mono
    (fun _ hx => P.read_at L.read α₀ hx)

end FormRead
end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.axis_derivative
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.read_at
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.FormRead.changes
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.FormRead.build
