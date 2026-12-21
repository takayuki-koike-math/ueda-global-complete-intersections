import SobolevFormsSupport

/-! # Recover the twisted elliptic frames from the forward expressions

The two formal adjoints follow from testing against compactly supported
forms. No assumption about extension, support propagation, or the
coordinate action of the adjoints occurs in the input.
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

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) X] {r : ℕ}
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ} {W : HolBundle.Object A s}
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {C : CoordinateCover (E := Fin n → ℝ) (r := r) B}

open CanonicalDual NativeDolbeault
open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE MeasureTheory
namespace SobolevFrames
variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {m q : ℕ} {b : A.Pure m} (T : SobolevFrames C (dualPresentation W) m (q+1))
    (D : Cover (dualPresentation W)) (g : Fundamental.Metric b) (h : (dualPresentation W).Metric)
    (α : AntiParameter W L) (hq : q+1+1 ≤ m)

def LocalPairing {t : ℕ} {F : Type} [AddCommGroup F] [Module ℂ F]
    (j : C.Index) (G : FlatLocal.Weight (C.chart j).target t)
    (P : L2Pairing F) (supp : F → Prop) (c : F →ₗ[ℂ] Chart n → Fiber t) :=
  ∀ u, supp u → ∀ w : Chart n → Fiber t,
    System.CompactIn (C.chart j).target w → EqOn (c u) w (C.chart j).target →
    ∀ x, P.pair x u = ∫ y, gramPair (G.mat y) (c x y) (w y)

local notation "A₀" => complex g h D q (T.equiv D)
local notation "Aτ" => flat g h D q (T.equiv D) α hq

structure LocalOperators where
  p : ℕ
  t : ℕ
  prv : ∀ j, Slot (T.chart j).dim s m q ≃ Fin p
  nxt : ∀ j, Slot (T.chart j).dim s m (q+1+1) ≃ Fin t
  model : ∀ j, FlatLocal.Model L (C.chart j).target p r t
  prevPair : ∀ j, LocalPairing j (model j).prev (A₀).prev (T.supported D j) (T.fields D j (prv j))
  midPair : ∀ j, LocalPairing j (model j).mid (A₀).mid
    (fun u => T.supported D j (T.equiv D u)) (middleCoordinates C j)
  nextPair : ∀ j, LocalPairing j (model j).next (A₀).next (T.supported D j) (T.fields D j (nxt j))
  d : ∀ u j, EqOn (C.coordinateValue ((A₀).d u) j)
    ((model j).d.base.act (T.fields D j (prv j) u)) (C.chart j).target
  δ : ∀ u j, EqOn (T.fields D j (nxt j) ((A₀).δ u))
    ((model j).δ.base.act (C.coordinateValue u j)) (C.chart j).target
  w : ∀ a u j y, y ∈ (C.chart j).target → ∀ i,
    C.coordinateValue ((Aτ).w a u) j y i = ∑ k, (model j).d.wedge a y i k * T.fields D j (prv j) u y k
  v : ∀ a u j y, y ∈ (C.chart j).target → ∀ i,
    T.fields D j (nxt j) ((Aτ).v a u) y i = ∑ k, (model j).δ.wedge a y i k * C.coordinateValue u j y k

variable {T D g h α hq}

def LocalOperators.frames (M : T.LocalOperators D g h α hq) : TwistedFrames C Aτ :=
  TwistedFrames.ofTests C Aτ M.p M.t M.model
    (fun j => T.fields D j (M.prv j)) (fun j => T.fields D j (M.nxt j))
    (fun j => T.tests D j (M.prv j) _ _ (M.prevPair j))
    (fun j => T.middleTests D j _ _ (M.midPair j))
    (fun j => T.tests D j (M.nxt j) _ _ (M.nextPair j))
    M.d M.δ M.w M.v
    (fun a j _ hu => T.supported_d D j α g h hq a hu)
    (fun a j _ hu => T.supported_δ D j α g h hq a hu)

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.LocalOperators.frames
