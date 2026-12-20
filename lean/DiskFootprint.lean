import DiskLocalAtlas
import LevelFootprint

/-! # Projection and domains of rotated angular charts -/
namespace ANNS.NormalTube.AngularFrame
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 830000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E] [T2Space M]
    (V : AngularFrame g F i) (T : DiskTube g F i) {t : ℝ}
    (ht : 0 < t) (hr : t < T.bound) {d n : ℕ}

include ht hr in
/-- Projection along the tubular map recovers the base, independently of
the choices of angular coordinates or any measurability of those choices. -/
theorem projection_circle (p : Y × ℝ) : T.N.projection T.z (V.circle t p) = p.1 := by
  change ((T.N.toChart T.z).symm ((T.N.toChart T.z) (V.point t p))).val.1 = p.1
  rw [(T.N.toChart T.z).left_inv (V.in_tube T ht.le hr.le p)]
  exact V.base _

variable (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y)
    {A : PositiveAtlas E M n} {x : M} {u : M → ℝ} (P : LevelChart A u x)

include ht in
theorem footprint {p : Y × ℝ}
    (h : V.circle t p ∈ (T.localChart U hU hr x P).patch.ambient) :
    T.radius x = t ∧ p.1 ∈ U (T.N.projection T.z x) := by
  have hh := T.footprint U hU hr x P h (V.radius T ht.le hr.le p)
  rw [V.projection_circle T ht hr p] at hh
  exact hh

include ht in
theorem regularHere_of (hc : ∀ y ∈ U (T.N.projection T.z x), ∀ a : ℝ,
    ContinuousAt V.e (y,t • KT3.Normal.dir a)) :
    V.RegularHere (T.localChart U hU hr x P).patch.ambient t :=
  fun p hp => hc _ (V.footprint T ht hr U hU P hp).2 p.2

variable (s : Side) (P : LevelChart A (fun y => s.definer t (T.radius y)) x)
    (c : OpenPartialHomeomorph Y (H d)) (Φ : Space n ≃L[ℝ] H d × ℝ)

/-- The open set and chart assumptions concern just a neighborhood of the
projected center. There is no assumption about the size of the ANNS patch. -/
theorem localRead_of (ht : 0 < t)
    (hs : U (T.N.projection T.z x) ⊆ c.source)
    (hc : ∀ y ∈ U (T.N.projection T.z x), ∀ a : ℝ,
      ContinuousAt V.e (y,t • KT3.Normal.dir a))
    (hp : ∀ z ∈ strip c period Φ, (chart c Φ z).1 ∈ U (T.N.projection T.z x) →
      ∃ q : M, V.circle t (chart c Φ z) ∈ (A.ref q).e.source ∧
        ContDiffAt ℝ 1 ((A.ref q).e ∘ V.polar c Φ) (KT3.SerreTube.Face.insert t z) ∧
        0 < (fderiv ℝ ((A.ref q).e ∘ V.polar c Φ) (KT3.SerreTube.Face.insert t z)).det) :
    V.LocalRead T s (T.localChart U hU hr x P) c Φ where
  regular := V.regularHere_of T ht hr U hU P hc
  cover _ h := ⟨hs (V.footprint T ht hr U hU P h.2).2,trivial⟩
  reference z h := hp z h.1 (V.footprint T ht hr U hU P h.2).2

end
end ANNS.NormalTube.AngularFrame

#print axioms ANNS.NormalTube.AngularFrame.projection_circle
#print axioms ANNS.NormalTube.AngularFrame.footprint
#print axioms ANNS.NormalTube.AngularFrame.localRead_of
