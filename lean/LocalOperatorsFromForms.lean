import LocalDbar
import LocalDbarSlots
import LocalDbarSymbol
import LocalGramOperators
import LocalWedge
import LocalWedgeExact

/-! # The two local pencils of the twisted complex on smooth forms

All three weights and all four forward expressions are read from the
same Sobolev frames. Symbol exactness follows at every nonzero real
covector, independently of the metric and of the flat parameter.
-/

open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.SmoothBundle ANNS.SmoothFunctions
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree ComplexTangent
open scoped Manifold ContDiff

namespace KT3
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536


open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE MeasureTheory

namespace LocalDbar

theorem principal_exact {m n p q s t u r : ℕ}
    (Φ : Chart n ≃L[ℝ] H m)
    (σ : Slot m s p q ≃ Fin t) (τ : Slot m s p (q+1) ≃ Fin u)
    (ρ : Slot m s p (q+1+1) ≃ Fin r)
    (y ξ : Chart n) (hξ : ξ ≠ 0) :
    Function.Exact ((base Φ σ τ).principal y ξ) ((base Φ τ ρ).principal y ξ) := by
  have h₁ : (base Φ σ τ).principal y ξ = action σ τ (covector Φ ξ) :=
    funext (principal Φ σ τ y ξ)
  have h₂ : (base Φ τ ρ).principal y ξ = action τ ρ (covector Φ ξ) :=
    funext (principal Φ τ ρ y ξ)
  rw [h₁,h₂]
  exact action_exact σ τ ρ _ (covector_ne_zero Φ hξ)

end LocalDbar

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) X] {r : ℕ}
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ} {W : HolBundle.Object A s}
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {C : CoordinateCover (E := Fin n → ℝ) (r := r) B}

open CanonicalDual NativeDolbeault
namespace SobolevFrames
variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {m q : ℕ} {b : A.Pure m} (T : SobolevFrames C (dualPresentation W) m (q+1))
    (D : Cover (dualPresentation W)) (g : Fundamental.Metric b) (h : (dualPresentation W).Metric)
    (α : AntiParameter W L) (hq : q+1+1 ≤ m)


def localPencil {k p t : ℕ} (j : C.Index)
    (σ : Slot (T.chart j).dim s m k ≃ Fin p)
    (τ : Slot (T.chart j).dim s m (k+1) ≃ Fin t) :
    FlatLocal.Pencil L (C.chart j).target p t where
  base := LocalDbar.base (T.realCoord j) σ τ
  base_smooth := LocalDbar.smooth (T.realCoord j) σ τ
  wedge := T.wedgeMatrix j α σ τ
  smooth := T.wedgeMatrix_smooth j α σ τ

def localModel {p t : ℕ} (j : C.Index)
    (σ : Slot (T.chart j).dim s m q ≃ Fin p)
    (τ : Slot (T.chart j).dim s m (q+1+1) ≃ Fin t) :
    FlatLocal.Model L (C.chart j).target p r t where
  prev := T.gramWeight g h j σ
  mid := T.gramWeight g h j (T.slot j)
  next := T.gramWeight g h j τ
  d := T.localPencil α j σ (T.slot j)
  δ := T.localPencil α j (T.slot j) τ
  exact y _ ξ hξ := LocalDbar.principal_exact (T.realCoord j) σ (T.slot j) τ y ξ hξ

/-- Reading the ANNS forms supplies all local operators, including their
adjacent dimensions, with the normalization of real chart volume indicated. -/
def operatorsFromForms (hΦ : ∀ j, MeasurePreserving (T.realCoord j) volume volume) :
    T.LocalOperators D g h α hq where
  p := Fintype.card (Slot (n/2) s m q)
  t := Fintype.card (Slot (n/2) s m (q+1+1))
  prv j := T.enumerate j m q
  nxt j := T.enumerate j m (q+1+1)
  model j := T.localModel g h α j (T.enumerate j m q) (T.enumerate j m (q+1+1))
  prevPair j := T.gramStage D g h hΦ j (T.enumerate j m q)
  midPair j := T.gramMiddle D g h hΦ j
  nextPair j := T.gramStage D g h hΦ j (T.enumerate j m (q+1+1))
  d u j := T.read_d D g h j (T.enumerate j m q) u
  δ u j := T.read_δ D g h j (T.enumerate j m (q+1+1)) u
  w := T.wedge_prev D g h α hq (fun j => T.enumerate j m q)
  v := T.wedge_next D g h α hq (fun j => T.enumerate j m (q+1+1))

end SobolevFrames
end
end KT3

#print axioms KT3.LocalDbar.principal_exact
#print axioms KT3.SobolevFrames.localModel
#print axioms KT3.SobolevFrames.operatorsFromForms
