import PieceMeasure

/-! # A single face transport assembled from smooth angular charts on Borel pieces -/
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

variable {ι : Type} [Countable ι] (π : X → Y) (κ : Y → ι)

/-- Only the part of the parameter space selected by κ is read; γ may be any
smooth extension covering the boundary patch, with projection π. -/
structure PiecePanel (i : ι) where
  γ : Y × ℝ → X
  c : OpenPartialHomeomorph Y (H d)
  hc : A.Admits ⟨d,c⟩
  Φ : Space (n+1) ≃L[ℝ] H d × ℝ
  preserves : MeasurePreserving Φ volume volume
  polar : PolarCoordinates P γ period c Φ s t
  projection : ∀ p, π (γ p) = p.1
  agree : ∀ p, κ p.1 = i → (γ p ∈ P.ambient ∨ Γ p ∈ P.ambient) → γ p = Γ p
  frame : ∀ p ∈ base P γ period, κ p.1 = i → ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = (HodgeVolume.factor g c (c p.1))⁻¹ ∧
      ∀ k, v p k = fderiv ℝ (C.chart (j p) ∘ γ ∘ chart c Φ) (coords c Φ p)
        (L (Pi.basisFun ℝ _ k))

variable {P g C Γ s t j v π κ}
namespace PiecePanel

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [Countable ι] in
theorem signed {i : ι} (R : PiecePanel P g C Γ s t j v π κ i)
    {p : Y × ℝ} (hp : p ∈ base P R.γ period) (hi : κ p.1 = i) :
    ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = s.out / HodgeVolume.factor g R.c (R.c p.1) ∧
      ∀ k, orient s (v p) k = fderiv ℝ
        (C.chart (j p) ∘ R.γ ∘ chart R.c R.Φ) (coords R.c R.Φ p) (L (Pi.basisFun ℝ _ k)) := by
  obtain ⟨L,hL,hv⟩ := R.frame p hp hi
  let J := fderiv ℝ (C.chart (j p) ∘ R.γ ∘ chart R.c R.Φ) (coords R.c R.Φ p)
  refine ⟨L.comp (moving n s 1),?_,?_⟩
  · rw [LinearMap.det_comp,det_moving,hL,div_one,mul_comm,div_eq_mul_inv]
  · apply orient_moving s 1 (J.comp L.toContinuousLinearMap)
    intro k
    rw [moving_apply]
    have he : scale n .inside 1 k = 1 := by
      cases k using Fin.cases <;> simp [scale,Side.out]
    rw [he,one_smul]
    exact hv k

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

def transport (R : ∀ i, PiecePanel P g C Γ s t j v π κ i)
    (π₀ : Space (n+1) → Y) (hπ : Measurable π₀)
    (he : ∀ z ∈ domain P, π₀ z = π (param P z))
    (hk : ∀ i, MeasurableSet {y | κ y = i})
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)
    (hw : tsupport w ⊆ P.ambient)
    (hj : ∀ p, Γ p ∈ (C.chart (j p)).source) :
    Transport C P (angularMeasure g) j
      (fun p => C.chart (j p) (Γ p)) (fun p => orient s (v p)) w := by
  let k := fun p : Y × ℝ => κ p.1
  let τ := κ ∘ π₀
  let d := fun i => (R i).polar.density g
  let f := fun i => σ P (R i).γ
  have hs : ∀ i, MeasurableSet {p | k p = i} := fun i => measurable_fst (hk i)
  have ht : ∀ i, MeasurableSet {z | τ z = i} := fun i => hπ (hk i)
  have hd : ∀ i, Measurable (d i) :=
    fun i => (R i).polar.measurable g (R i).hc measurableSet_Ico
  have hf : ∀ i, AEMeasurable (f i) ((angularMeasure g).withDensity (d i)) :=
    fun i => (R i).polar.aemeasurable g measurableSet_Ico _
  have hm : ∀ i, ((angularMeasure g).withDensity (d i)).map (f i) = volume.restrict (domain P) :=
    fun i => (R i).polar.change g (R i).hc (R i).preserves measurableSet_Ico
  have hp (i) (p : Y × ℝ) (h : d i p ≠ 0) : τ (f i p) = k p := by
    have h' := ((R i).polar.density_ne g (R i).hc).mp h
    obtain ⟨ha,hb⟩ := (R i).polar.toWindow.point h'.2
    change κ (π₀ (σ P (R i).γ p)) = κ p.1
    rw [he _ ha,hb,(R i).projection]
  obtain ⟨ha,hb⟩ := Piece.change hs ht hd hf hm hp
  refine ⟨fun p => f (k p) p,fun p => d (k p) p,Piece.measurable hs hd,
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top),ha,hb,?_,?_⟩
  · have hper : ∀ᵐ p ∂angularMeasure g, p.2 ∈ period :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
    filter_upwards [hper] with p hper h
    rw [(C.chart (j p)).left_inv (hj p)]
    by_contra hn
    have hm := hw (subset_tsupport _ (show Γ p ∈ Function.support w from hn))
    have he' := (R (k p)).agree p rfl (.inr hm)
    exact ((R (k p)).polar.density_ne g (R (k p)).hc).mpr
      ⟨⟨trivial,hper⟩,show (R (k p)).γ p ∈ P.ambient by rwa [he']⟩ h
  · filter_upwards with p h
    let K := R (k p)
    have hh := (K.polar.density_ne g K.hc).mp h
    have he' := K.agree p rfl (.inl hh.2)
    obtain ⟨hd',ha'⟩ := K.polar.toWindow.point hh.2
    obtain ⟨L,hL,hv⟩ := K.signed hh rfl
    rw [(C.chart _).left_inv (hj p)]
    refine ⟨hd',(C.chart _).map_source (hj p),ha'.trans he',_,
      K.polar.frame_det g K.hc hh L hL,?_⟩
    intro l
    rw [hv,K.polar.chain C hh (j p) (by rw [he']; exact hj p)]
    rfl

variable [T2Space X] [CompactSpace X] {J : Type} {B : ANNS.EmbeddedBoundary.Atlas E Ω (n+1) J}

/-- Projection is needed only on the actual open face of a chart. -/
def cover (R : ∀ x i, PiecePanel (B.patch x) g C Γ s t j v π κ i)
    (hp : ∀ x, ContinuousOn (π ∘ param (B.patch x)) (domain (B.patch x)))
    (hk : ∀ i, MeasurableSet {y | κ y = i})
    (hj : ∀ p, Γ p ∈ (C.chart (j p)).source) (a : Y) :
    Cover C B ((HodgeVolume.dV g).prod (volume.restrict (Icc (0:ℝ) (2*Real.pi)))) j
      (fun p => C.chart (j p) (Γ p)) (fun p => orient s (v p)) := by
  classical
  rw [angular_seam]
  let Q := B.partition ⟨univ,isCompact_univ⟩
  refine ⟨Q,fun i => ?_⟩
  let x := Q.chart i
  let P := B.patch x
  let π₀ := fun z => if z ∈ domain P then π (param P z) else a
  have hπ : Measurable π₀ :=
    Measurable.dite (f := (domain P).domRestrict (π ∘ param P))
      (g := fun _ => a) (continuousOn_iff_continuous_domRestrict.mp (hp x)).measurable
      measurable_const (edge_open P).measurableSet
  exact transport (R x) π₀ hπ (fun z hz => ite_eq_left hz) hk (Q.weight i) (Q.subordinate i) hj

end PiecePanel
end
end KT3.SerreTube.Face
#print axioms KT3.SerreTube.Face.PiecePanel.signed
#print axioms KT3.SerreTube.Face.PiecePanel.transport
#print axioms KT3.SerreTube.Face.PiecePanel.cover
