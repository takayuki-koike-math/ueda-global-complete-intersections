import DiskRotation
import FaceLocalApplications

/-! # Disk-tube atlas from locally regular rotated frames

Choose only measurable phase shifts globally. Each adjusted frame needs
regularity on its own patch. Neither the assignment of a reference frame
nor the angular parameter choices need be continuous globally. -/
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

structure LocalPatch where
  u : Y → ℂ
  unit : ∀ y, ‖u y‖ = 1
  measurable : Measurable u
  c : OpenPartialHomeomorph Y (H d)
  hc : B.Admits ⟨d,c⟩
  Φ : Space (n+1) ≃L[ℝ] H d × ℝ
  preserves : MeasurePreserving Φ volume volume
  read : (V.spin u unit).LocalRead T s P c Φ
  frame : ∀ p ∈ KT3.SerreTube.Face.base P.patch ((V.spin u unit).circle t) period,
    let q := FiberRotation.rotate (-argument u) p
    ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = (HodgeVolume.factor gy c (c p.1))⁻¹ ∧
      ∀ k, v q k = fderiv ℝ
      (C.chart (j q) ∘ (V.spin u unit).circle t ∘ chart c Φ) (coords c Φ p)
      (L (Pi.basisFun ℝ _ k))

variable {V T s P gy C j v}

def LocalPatch.panel (D : V.LocalPatch T s P gy C j v)
    (ht : 0 < t) (hr : t < T.bound)
    (hj : ∀ p, V.circle t p ∈ (C.chart (j p)).source) :
    LocalPanel P.patch gy C (V.circle t) s t j v := by
  let a := argument D.u
  let ξ := FiberRotation.rotate (-a)
  refine ⟨(V.spin D.u D.unit).circle t,j ∘ ξ,v ∘ ξ,?_,
    ⟨D.c,D.hc,D.Φ,D.preserves,(V.spin D.u D.unit).coordinates T s P D.c D.Φ ht hr D.read,D.frame⟩,
    FiberRotation.rotate a,KT3.Normal.arg_preserving (HodgeVolume.dV gy) D.measurable,
    Eventually.of_forall (V.spin_circle D.u D.unit t),?_⟩
  · intro p
    rw [V.circle_spin]
    exact hj _
  · have hp : ∀ᵐ p ∂angularMeasure gy, p.2 ∈ period :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
    filter_upwards [hp] with p h _
    exact ⟨congrArg j (FiberRotation.inverse a h),congrArg v (FiberRotation.inverse a h)⟩

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
theorem vacant (V : AngularFrame g F i) (T : DiskTube g F i)
    (ht : 0 < t) (hr : t < T.bound) (s : Side)
    (P : LevelChart A (fun y => s.definer t (T.radius y)) x)
    (h : ¬ ∃ y ∈ P.a.e.source, T.radius y = t) :
    domain P.patch = ∅ ∧ ∀ p : Y × ℝ, p.2 ∈ period → V.circle t p ∉ P.patch.ambient := by
  constructor
  · apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have he : s.definer t (T.radius (P.a.e.symm (Patch.face z))) = 0 := by
      apply (P.levels _ (P.a.e.map_target hz)).mpr
      rw [P.a.e.right_inv hz]
      rfl
    rw [Side.definer_eq] at he
    exact h ⟨_,P.a.e.map_target hz,
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by cases s <;> simp [Side.out]))⟩
  · exact fun p _ hp => h ⟨_,hp,V.radius T ht.le hr.le p⟩

/-- On a chart meeting the boundary one may choose a fresh measurable
rotation and a frame regular in that chart. -/
theorem localAtlas (V : AngularFrame g F i) (T : DiskTube g F i)
    (ht : 0 < t) (hr : t < T.bound) (s : Side)
    (P : ∀ x, LevelChart A (fun y => s.definer t (T.radius y)) x)
    (h : Continuous (fun y => s.definer t (T.radius y)))
    (hj : ∀ p, V.circle t p ∈ (C.chart (j p)).source)
    (D : ∀ x, (∃ y ∈ (P x).a.e.source, T.radius y = t) →
      Nonempty (V.LocalPatch T s (P x) gy C j v)) :
    LocalAtlas gy C (V.circle t) s t j v (A.level h P) where
  source := hj
  local_data x := by
    by_cases hx : ∃ y ∈ (P x).a.e.source, T.radius y = t
    · obtain ⟨L⟩ := D x hx
      exact Or.inr ⟨L.panel ht hr hj⟩
    · exact Or.inl (V.vacant T ht hr s (P x) hx)

theorem innerAtlas (V : AngularFrame g F i) (T : DiskTube g F i)
    (hd : Module.finrank ℝ E = n+1+1) (ht : 0 < t) (hr : t < T.bound)
    (hj : ∀ p, V.circle t p ∈ (C.chart (j p)).source)
    (D : ∀ x, (∃ y ∈ (T.innerChart A hd ht hr x).a.e.source, T.radius y = t) →
      Nonempty (V.LocalPatch T .inside (T.innerChart A hd ht hr x) gy C j v)) :
    LocalAtlas gy C (V.circle t) .inside t j v
      (A.level (continuous_const.sub T.radius_continuous) (T.innerChart A hd ht hr)) :=
  V.localAtlas T ht hr .inside (T.innerChart A hd ht hr) (continuous_const.sub T.radius_continuous) hj D

theorem outerAtlas (V : AngularFrame g F i) (T : DiskTube g F i)
    (hd : Module.finrank ℝ E = n+1+1) (ht : 0 < t) (hr : t < T.bound)
    (hj : ∀ p, V.circle t p ∈ (C.chart (j p)).source)
    (D : ∀ x, (∃ y ∈ (T.outerChart A hd ht hr x).a.e.source, T.radius y = t) →
      Nonempty (V.LocalPatch T .outside (T.outerChart A hd ht hr x) gy C j v)) :
    LocalAtlas gy C (V.circle t) .outside t j v
      (A.level (T.radius_continuous.sub continuous_const) (T.outerChart A hd ht hr)) :=
  V.localAtlas T ht hr .outside (T.outerChart A hd ht hr) (T.radius_continuous.sub continuous_const) hj D

end
end ANNS.NormalTube.AngularFrame

#print axioms ANNS.NormalTube.AngularFrame.LocalPatch.panel
#print axioms ANNS.NormalTube.AngularFrame.vacant
#print axioms ANNS.NormalTube.AngularFrame.localAtlas
#print axioms ANNS.NormalTube.AngularFrame.innerAtlas
#print axioms ANNS.NormalTube.AngularFrame.outerAtlas
