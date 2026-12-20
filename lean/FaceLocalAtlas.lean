import FaceReindex
import FaceSignedAtlas

/-! # Changes of angular parameter on independently trivialized patches -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6900


variable {Y : Type} [TopologicalSpace Y] {X E : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} {d n : ℕ} (P : Patch E Ω (n+1))
    {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y} {b : A.Pure d}
    (g : Fundamental.Metric b)
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Bundle.Trivial X (Fin 1 → ℂ)))
    (Γ : Y × ℝ → X) (s : Side) (t : ℝ)
    (j : Y × ℝ → C.Index) (v : Y × ℝ → Fin (n+1) → E)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

abbrev angularMeasure := (HodgeVolume.dV g).prod (volume.restrict period)

/-- The angular change of variables and overlap conditions on one patch.
The actual frames are compared before the sign of the angular vector is applied. -/
structure LocalPanel where
  γ : Y × ℝ → X
  a : Y × ℝ → C.Index
  r : Y × ℝ → Fin (n+1) → E
  source : ∀ p, γ p ∈ (C.chart (a p)).source
  read : Panel P g C γ s t a r
  ξ : Y × ℝ → Y × ℝ
  preserves : MeasurePreserving ξ (angularMeasure g) (angularMeasure g)
  points : ∀ᵐ p ∂angularMeasure g, γ (ξ p) = Γ p
  frames : ∀ᵐ p ∂angularMeasure g, Γ p ∈ P.ambient →
    a (ξ p) = j p ∧ r (ξ p) = v p

def LocalPanel.transport {P : Patch E Ω (n+1)} {g : Fundamental.Metric b} {C Γ s t j v}
    (R : LocalPanel P g C Γ s t j v) (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)
    (hw : tsupport w ⊆ P.ambient) (hj : ∀ p, Γ p ∈ (C.chart (j p)).source) :
    LocalTransport C P (angularMeasure g) j
      (fun p => C.chart (j p) (Γ p)) (fun p => orient s (v p)) w := by
  refine ⟨R.a,(fun p => C.chart (R.a p) (R.γ p)),(fun p => orient s (R.r p)),
    R.read.transport w hw R.source,R.ξ,R.preserves,?_⟩
  filter_upwards [R.points,R.frames] with p hp hf
  simp only [Function.comp_apply]
  rw [(C.chart _).left_inv (R.source (R.ξ p)),
    (C.chart _).left_inv (hj p),hp]
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨ha,hr⟩ := hf h
  rw [ha,hr]
  exact ⟨rfl,rfl,rfl⟩

variable [T2Space X] [CompactSpace X] {ι : Type} (B : ANNS.EmbeddedBoundary.Atlas E Ω (n+1) ι)

/-- The changes of angular variable refer to the same set-theoretic Γ.
There is no continuity requirement on Γ. -/
structure LocalAtlas where
  source : ∀ p, Γ p ∈ (C.chart (j p)).source
  local_data : ∀ i, (domain (B.patch i) = ∅ ∧
    ∀ p : Y × ℝ, p.2 ∈ period → Γ p ∉ (B.patch i).ambient) ∨
    Nonempty (LocalPanel (B.patch i) g C Γ s t j v)

variable {g C Γ s t j v B}

def LocalAtlas.cover (D : LocalAtlas g C Γ s t j v B) :
    Cover C B ((HodgeVolume.dV g).prod (volume.restrict (Icc (0:ℝ) (2*Real.pi)))) j
      (fun p => C.chart (j p) (Γ p)) (fun p => orient s (v p)) := by
  rw [angular_seam]
  apply Cover.ofLocal
  intro i w hw
  rcases D.local_data i with ⟨he,ha⟩ | h
  · refine ⟨⟨j,(fun p => C.chart (j p) (Γ p)),(fun p => orient s (v p)),
      vacant _ g C Γ j _ he ha w hw D.source,id,MeasurePreserving.id _,?_⟩⟩
    exact Eventually.of_forall fun _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨(Classical.choice h).transport w hw D.source⟩

end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.LocalPanel.transport
#print axioms KT3.SerreTube.Face.LocalAtlas.cover
