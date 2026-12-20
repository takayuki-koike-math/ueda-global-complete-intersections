import BorelSpin
import PolarJacobian
import DiskShrunk

/-! # Reduction to Cartesian coordinates in a local normal frame -/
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

structure CartesianPatch (A : PositiveAtlas E M (n+1)) (V : AngularFrame g F i)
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
      ∃ f : Model (n+1) → Model (n+1),
        let x := KT3.SerreTube.Face.insert t z
        (A.ref q).e ∘ (V.spin u unit).polar c Φ =ᶠ[𝓝 x] f ∘ Polar.polar ∧
        ContDiffAt ℝ 1 f (Polar.polar x) ∧ 0 < (fderiv ℝ f (Polar.polar x)).det
  frame : ∀ p : Y × ℝ, p.1 ∈ S → p.2 ∈ period →
    let q := FiberRotation.rotate (-argument u) p
    ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = (HodgeVolume.factor gy c (c p.1))⁻¹ ∧
      ∀ k, v q k = fderiv ℝ
      (C.chart (j q) ∘ (V.spin u unit).circle t ∘ chart c Φ) (coords c Φ p)
      (L (Pi.basisFun ℝ _ k))


variable {gy C j v V} {S : Set Y}

def CartesianPatch.toBase (D : CartesianPatch gy C j v A V t S) (ht : 0 < t) :
    BasePatch gy C j v A V t S where
  u := D.u
  unit := D.unit
  measurable := D.measurable
  c := D.c
  hc := D.hc
  Φ := D.Φ
  preserves := D.preserves
  sub := D.sub
  regular := D.regular
  reference := by
    intro z hz he
    obtain ⟨q,hq,f,hf,hs,hp⟩ := D.reference z hz he
    let x := KT3.SerreTube.Face.insert t z
    have h : 0 < x 0 := ht
    refine ⟨q,hq,?_,?_⟩
    · exact (hs.comp x ((Polar.smooth.of_le (by simp)).contDiffAt)).congr_of_eventuallyEq hf
    · rw [hf.fderiv_eq]
      exact Polar.jac_comp_pos h (hs.differentiableAt one_ne_zero) hp
  frame := D.frame

end
end ANNS.NormalTube.AngularFrame
#print axioms ANNS.NormalTube.AngularFrame.CartesianPatch.toBase
