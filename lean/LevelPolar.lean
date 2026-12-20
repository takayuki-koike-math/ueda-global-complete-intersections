import LevelParam
import FaceSignedAtlas

/-! # Positive reference boxes and circular regular levels

For the atlas of a regular level the half-space height, orientation and face
equations are automatic. The remaining sign test is the ordinary ambient
orientation of the parametrization in any positive reference box. -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7000

variable {Y X E : Type} [TopologicalSpace Y] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {d n : ℕ} (u : X → ℝ) (Γ : Y × ℝ → X)

/-- One revolution parametrizes the entire regular level. -/
structure CircleLevel : Prop where
  cont : Continuous Γ
  zero : ∀ p, u (Γ p) = 0
  one : InjOn Γ (univ ×ˢ period)
  onto : ∀ x, u x = 0 → ∃ p ∈ univ ×ˢ period, Γ p = x

variable {u Γ} {R : PositiveAtlas E X n} {x : X} (P : LevelChart R u x)
    (D : CircleLevel u Γ)

include D in
theorem CircleLevel.window : Window P.patch Γ period where
  cont _ _ := D.cont.continuousAt
  on_face p h := ⟨(D.zero p).ge,(P.levels _ h).mp (D.zero p)⟩
  one := D.one
  onto z hz := by
    have h : u (param P.patch z) = 0 := by
      apply (P.levels _ (P.a.e.map_target hz)).mpr
      rw [P.a.e.right_inv hz]
      rfl
    exact D.onto _ h

include D in
theorem CircleLevel.vacant (h : ¬(base P.patch Γ period).Nonempty) :
    domain P.patch = ∅ ∧ ∀ p : Y × ℝ, p.2 ∈ period → Γ p ∉ P.patch.ambient := by
  have he := Set.not_nonempty_iff_eq_empty.mp h
  refine ⟨?_,fun p hp he' => h ⟨p,⟨trivial,hp⟩,he'⟩⟩
  rw [← (D.window P).image,he,image_empty]

variable (c : OpenPartialHomeomorph Y (H d)) (Φ : Space n ≃L[ℝ] H d × ℝ)
    (s : Side) (t : ℝ)

/-- In a presentation with reference box R.ref q the first input of Ψ
is the increasing radius. Its restriction at t gives the boundary map. -/
structure LevelPolar where
  cover : base P.patch Γ period ⊆ c.source ×ˢ univ
  Ψ : Model n → X
  slice : ∀ z, Ψ (insert t z) = Γ (chart c Φ z)
  cont : ∀ z ∈ windowSet P.patch Γ period c Φ, ContinuousAt Ψ (insert t z)
  radius : ∀ z ∈ windowSet P.patch Γ period c Φ, ∀ᶠ w in 𝓝 (insert t z),
    u (Ψ w) = s.definer t (w 0)
  reference : ∀ z ∈ windowSet P.patch Γ period c Φ, ∃ q : X,
    Ψ (insert t z) ∈ (R.ref q).e.source ∧
    ContDiffAt ℝ 1 ((R.ref q).e ∘ Ψ) (insert t z) ∧
    0 < (fderiv ℝ ((R.ref q).e ∘ Ψ) (insert t z)).det

namespace LevelPolar
variable {P c Φ s t} (L : LevelPolar (Γ := Γ) P c Φ s t)

theorem mem {z : Space n} (h : z ∈ windowSet P.patch Γ period c Φ) :
    L.Ψ (insert t z) ∈ P.a.e.source := by
  rw [L.slice]
  exact h.2

theorem oriented {z : Space n} (h : z ∈ windowSet P.patch Γ period c Φ) :
    ContDiffAt ℝ 1 (P.a.e ∘ L.Ψ) (insert t z) ∧
      0 < P.sign * (fderiv ℝ (P.a.e ∘ L.Ψ) (insert t z)).det := by
  obtain ⟨q,hq,hs,hp⟩ := L.reference z h
  exact P.positive_param (L.mem h) (L.cont z h) q hq hs hp

def ofWindow (D : Window P.patch Γ period) : PolarCoordinates P.patch Γ period c Φ s t where
  toWindow := D
  cover := L.cover
  F := P.a.e ∘ L.Ψ
  slice _ _ := Eventually.of_forall fun z => by
    rw [Function.comp_apply,L.slice]
    rfl
  smooth _ h := (L.oriented h).1
  radial z h := by
    apply Defining.radius
    have hz : u (L.Ψ (insert t z)) = 0 := by
      rw [L.slice]
      exact (P.levels _ h.2).mpr (D.on_face _ h.2).2
    have he := P.height _ (L.mem h) hz
    filter_upwards [(L.cont z h).eventually he,L.radius z h] with w hw hw'
    exact hw.trans hw'
  positive _ h := (L.oriented h).2

def coordinates (D : CircleLevel u Γ) : PolarCoordinates P.patch Γ period c Φ s t :=
  L.ofWindow (D.window P)

end LevelPolar

section FullAtlas

variable {R : PositiveAtlas E X (n+1)} {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y}
    {b : A.Pure d} (g : Fundamental.Metric b)
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Bundle.Trivial X (Fin 1 → ℂ)))
    (j : Y × ℝ → C.Index) (v : Y × ℝ → Fin (n+1) → E)
    (P : LevelChart R u x)

/-- Only charts meeting the boundary require polar data. -/
structure LevelPanel (Γ : Y × ℝ → X) where
  c : OpenPartialHomeomorph Y (H d)
  hc : A.Admits ⟨d,c⟩
  Φ : Space (n+1) ≃L[ℝ] H d × ℝ
  preserves : MeasurePreserving Φ volume volume
  polar : LevelPolar (Γ := Γ) P c Φ s t
  frame : ∀ p ∈ base P.patch Γ period, ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = (HodgeVolume.factor g c (c p.1))⁻¹ ∧
      ∀ k, v p k =
    fderiv ℝ (C.chart (j p) ∘ Γ ∘ chart c Φ) (coords c Φ p)
      (L (Pi.basisFun ℝ _ k))

theorem SignedAtlas.ofLevel (D : CircleLevel u Γ) (hu : Continuous u)
    (B : ∀ x, LevelChart R u x)
    (source : ∀ p, Γ p ∈ (C.chart (j p)).source)
    (data : ∀ x, (base (B x).patch Γ period).Nonempty →
      Nonempty (LevelPanel s t g C j v (B x) Γ)) :
    SignedAtlas g C Γ s t j v (R.level hu B) where
  source := source
  local_data x := by
    by_cases hx : (base (B x).patch Γ period).Nonempty
    · obtain ⟨L⟩ := data x hx
      exact Or.inr ⟨⟨L.c,L.hc,L.Φ,L.preserves,L.polar.coordinates D,L.frame⟩⟩
    · exact Or.inl (D.vacant (B x) hx)

end FullAtlas
end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.CircleLevel.window
#print axioms KT3.SerreTube.Face.CircleLevel.vacant
#print axioms KT3.SerreTube.Face.LevelPolar.oriented
#print axioms KT3.SerreTube.Face.LevelPolar.ofWindow
#print axioms KT3.SerreTube.Face.LevelPolar.coordinates
#print axioms KT3.SerreTube.Face.SignedAtlas.ofLevel
