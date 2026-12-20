import DiskFootprint

/-! # A single family of base-patch readings for both sides of the level

The data below refer only to neighborhoods U y in the base, the positive
reference atlas, and the angular and horizontal vectors. They are independent
of the shrinking of the half-space patches and of the choice of side. -/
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
    {d n : ℕ} {A : PositiveAtlas E M (n+1)} (s : Side)
    {x : M} (P : LevelChart A (fun y => s.definer t (T.radius y)) x)
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {B : ANNS.ChapterIII.ComplexGeometry.Atlas Y} {b : B.Pure d}
    (gy : Fundamental.Metric b)
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (j : Y × ℝ → C.Index) (v : Y × ℝ → Fin (n+1) → E)

structure BasePatch (A : PositiveAtlas E M (n+1)) (V : AngularFrame g F i)
    (t : ℝ) (S : Set Y) where
  u : Y → ℂ
  unit : ∀ y, ‖u y‖ = 1
  measurable : Measurable u
  c : OpenPartialHomeomorph Y (H d)
  hc : B.Admits ⟨d,c⟩
  Φ : Space (n+1) ≃L[ℝ] H d × ℝ
  preserves : MeasurePreserving Φ volume volume
  sub : S ⊆ c.source
  regular : ∀ y ∈ S, ∀ a : ℝ,
    ContinuousAt (V.spin u unit).e (y,t • KT3.Normal.dir a)
  reference : ∀ z ∈ strip c period Φ, (chart c Φ z).1 ∈ S →
    ∃ q : M, (V.spin u unit).circle t (chart c Φ z) ∈ (A.ref q).e.source ∧
      ContDiffAt ℝ 1 ((A.ref q).e ∘ (V.spin u unit).polar c Φ) (KT3.SerreTube.Face.insert t z) ∧
      0 < (fderiv ℝ ((A.ref q).e ∘ (V.spin u unit).polar c Φ) (KT3.SerreTube.Face.insert t z)).det
  frame : ∀ p : Y × ℝ, p.1 ∈ S → p.2 ∈ period →
    let q := FiberRotation.rotate (-argument u) p
    ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = (HodgeVolume.factor gy c (c p.1))⁻¹ ∧
      ∀ k, v q k = fderiv ℝ
      (C.chart (j q) ∘ (V.spin u unit).circle t ∘ chart c Φ) (coords c Φ p)
      (L (Pi.basisFun ℝ _ k))

variable {V T gy C j v} (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y)
    (ht : 0 < t) (hr : t < T.bound)

def BasePatch.toPatch (D : BasePatch gy C j v A V t (U (T.N.projection T.z x)))
    (ht : 0 < t) : V.LocalPatch T s (T.localChart U hU hr x P) gy C j v where
  u := D.u
  unit := D.unit
  measurable := D.measurable
  c := D.c
  hc := D.hc
  Φ := D.Φ
  preserves := D.preserves
  read := (V.spin D.u D.unit).localRead_of T hr U hU s P D.c D.Φ ht D.sub D.regular D.reference
  frame p hp := D.frame p
    ((V.spin D.u D.unit).footprint T ht hr U hU P hp.2).2 hp.1.2

variable (T) (V)

theorem innerShrunk (hd : Module.finrank ℝ E = n+1+1)
    (hj : ∀ p, V.circle t p ∈ (C.chart (j p)).source)
    (D : ∀ y, Nonempty (BasePatch gy C j v A V t (U y))) :
    LocalAtlas gy C (V.circle t) .inside t j v
      (A.level (continuous_const.sub T.radius_continuous) (fun x =>
        T.localChart U hU hr x (T.innerChart A hd ht hr x))) := by
  apply V.localAtlas T ht hr .inside _ _ hj
  intro x _
  obtain ⟨L⟩ := D (T.N.projection T.z x)
  exact ⟨L.toPatch (s := .inside) (P := T.innerChart A hd ht hr x)
    (U := U) (hU := hU) (hr := hr) ht⟩

theorem outerShrunk (hd : Module.finrank ℝ E = n+1+1)
    (hj : ∀ p, V.circle t p ∈ (C.chart (j p)).source)
    (D : ∀ y, Nonempty (BasePatch gy C j v A V t (U y))) :
    LocalAtlas gy C (V.circle t) .outside t j v
      (A.level (T.radius_continuous.sub continuous_const) (fun x =>
        T.localChart U hU hr x (T.outerChart A hd ht hr x))) := by
  apply V.localAtlas T ht hr .outside _ _ hj
  intro x _
  obtain ⟨L⟩ := D (T.N.projection T.z x)
  exact ⟨L.toPatch (s := .outside) (P := T.outerChart A hd ht hr x)
    (U := U) (hU := hU) (hr := hr) ht⟩

end
end ANNS.NormalTube.AngularFrame

#print axioms ANNS.NormalTube.AngularFrame.BasePatch.toPatch
#print axioms ANNS.NormalTube.AngularFrame.innerShrunk
#print axioms ANNS.NormalTube.AngularFrame.outerShrunk
