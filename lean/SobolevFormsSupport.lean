import SobolevFormsTests
import NativeTwist

/-! # Locality of the twisted Dolbeault differential

Use vanishing of a restriction off the compact set. The identity is
proved for the actual wedge on forms, with no symbol hypotheses. -/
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

variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {r : ℕ}
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ} {W : HolBundle.Object A s}
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {C : CoordinateCover (E := E) (r := r) B}
    {p q : ℕ}

open CanonicalDual Bidegree.WithFrame Bidegree.WithFrame.Connection
namespace SobolevFrames

variable (T : SobolevFrames C (dualPresentation W) p q)
    (D : Cover (dualPresentation W)) (j : C.Index) (α : AntiParameter W L)
    [T2Space X]

theorem supported_twisted {m l : ℕ} (a : L) {u : D.Global m l} {v : D.Global m (l+1)}
    (hu : T.supported D j u)
    (h : D.readForm m (l+1) v =
      (dualPresentation W).dbar ⊤ m l (D.readForm m l u) -
        α.wedge m l a (D.readForm m l u)) :
    T.supported D j v := by
  obtain ⟨K,hK,hsub,hzero⟩ := hu
  let P := dualPresentation W
  let U : Opens X := ⟨Kᶜ,hK.isClosed.isOpen_compl⟩
  have he : P.restrictForm m l (le_top : U ≤ ⊤) (D.readForm m l u) = 0 := by
    apply Form.point_ext
    intro c x hx hn i
    rw [Form.point_restrict _ _ _ hx hn,hzero c x hx hn,Form.point_zero]
  have hw : P.restrictForm m (l+1) (le_top : U ≤ ⊤) (α.wedge m l a (D.readForm m l u)) = 0 := by
    apply Form.ext
    intro c hc i
    let d : P.Inside ⊤ := ⟨c,hc.trans le_top⟩
    have hn : (D.readForm m l u).val d i = 0 := by
      change (P.restrictForm m l (le_top : U ≤ ⊤) (D.readForm m l u)).val ⟨c,hc⟩ i = 0
      rw [he]
      rfl
    change (α.form a).val d * (D.readForm m l u).val d i = 0
    rw [hn,mul_zero]
  have hv : P.restrictForm m (l+1) (le_top : U ≤ ⊤) (D.readForm m (l+1) v) = 0 := by
    rw [h,map_sub,P.dbar_restrict,he,map_zero,hw,sub_zero]
  refine ⟨K,hK,hsub,?_⟩
  intro c x hx hn i
  rw [← Form.point_restrict _ _ (le_top : U ≤ ⊤) hx hn,hv,Form.point_zero]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {m k : ℕ} {b : A.Pure m} (g : Fundamental.Metric b)
    (h : (dualPresentation W).Metric) (hq : k+1+1 ≤ m)
    (R : SobolevFrames C (dualPresentation W) m (k+1))

theorem supported_d (a : L) {u : D.Global m k} (hu : R.supported D j u) :
    R.supported D j (R.equiv D (((NativeDolbeault.flat g h D k (R.equiv D) α hq).twisted a).d u)) :=
  R.supported_twisted D j α a hu (NativeDolbeault.flat_map g h D k (R.equiv D) α hq a u)

theorem supported_δ (a : L) {u : C.compatible} (hu : R.supported D j (R.equiv D u)) :
    R.supported D j (((NativeDolbeault.flat g h D k (R.equiv D) α hq).twisted a).δ u) := by
  apply R.supported_twisted D j α a hu
  let R' := NativeDolbeault.read g h D k (R.equiv D)
  change R'.next ((NativeDolbeault.complex g h D k (R.equiv D)).δ u - α.midAction R' a u) = _
  rw [map_sub,R'.read_δ,α.read_mid]
  rfl

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.supported_twisted
#print axioms KT3.SobolevFrames.supported_d
#print axioms KT3.SobolevFrames.supported_δ
