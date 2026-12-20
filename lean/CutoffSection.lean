module

public import ANNS.ChapterI.ManifoldSmoothPullback
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Linear cutoff of forms pulled back by a locally smooth map

The same scalar cutoff is used for the whole family. The map need only
be smooth on an open neighbourhood of the fixed closed set. The form
agrees with the pullback as a germ at every point of that closed set.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7600
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldExteriorDerivative
variable {E M V N G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace V N] {p : ℕ}
    [AddCommGroup G] [Module ℝ G]
    {U K : Set N} {τ : N → M}
    {c : OpenPartialHomeomorph N V} {d : OpenPartialHomeomorph M E}
    {y : V} {x : N}

theorem coordinate_pullback_at (η : Section (E := E) (M := M) p)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hy : y ∈ c.target) (hx : τ (c.symm y) ∈ d.source)
    (ht : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ (c.symm y)) :
    coordinate c (sectionPullback τ η) y =
      FormPullback.pullback (d ∘ τ ∘ c.symm) (coordinate d η) y := by
  have ht' := ht.mdifferentiableAt (by simp)
  have hi := (ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt_symm hy
  refine Eq.trans ?_ (pullback_chart d hd (τ ∘ c.symm) η hx (ht'.comp y hi))
  have H := mfderiv_comp y ht' hi
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [coordinate,sectionPullback,pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,H]
  rfl

theorem coordinate_pullback_germ (η : Section (E := E) (M := M) p)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hy : y ∈ c.target) (hx : τ (c.symm y) ∈ d.source)
    (ho : IsOpen U) (hu : c.symm y ∈ U) (ht : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ U) :
    coordinate c (sectionPullback τ η) =ᶠ[𝓝 y]
      FormPullback.pullback (d ∘ τ ∘ c.symm) (coordinate d η) := by
  have hi := c.continuousAt_symm hy
  have hτ := (ht.contMDiffAt (ho.mem_nhds hu)).continuousAt.comp hi
  filter_upwards [c.open_target.eventually_mem hy,hi.eventually (ho.eventually_mem hu),
    hτ.eventually (d.open_source.eventually_mem hx)] with z hz hzu hzd
  exact coordinate_pullback_at η hc hd hz hzd (ht.contMDiffAt (ho.mem_nhds hzu))

theorem pullback_chart_smooth
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hy : y ∈ c.target) (hx : τ (c.symm y) ∈ d.source)
    (ht : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ (c.symm y)) :
    ContDiffAt ℝ ∞ (d ∘ τ ∘ c.symm) y :=
  chart_comp_smoothAt d hd (τ ∘ c.symm) hx (ht.comp y
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hy)))

/-- A cutoff equal to one near K and locally zero off U. -/
structure Cutoff (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Type} [TopologicalSpace N] [ChartedSpace V N] (K U : Set N) where
  χ : N → ℝ
  smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ χ
  one : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1
  zero : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0

namespace Cutoff

theorem exists_cutoff [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N]
    [CompactSpace N] [T2Space N] (hK : IsClosed K) (ho : IsOpen U) (h : K ⊆ U) :
    Nonempty (Cutoff V K U) := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK.isCompact ho h
  obtain ⟨a,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,V) hK hKL (n := ⊤)
  refine ⟨a,a.contMDiff,fun x hx => h1.filter_mono (nhds_le_nhdsSet hx),?_⟩
  intro x hx
  exact (hL.isClosed.isOpen_compl.eventually_mem (show x ∈ Lᶜ from fun he => hx (hLU he))).mono
    (fun y hy => h0 y hy)

variable (a : Cutoff V K U) (τ : N → M) (η : G →ₗ[ℝ] Section (E := E) (M := M) p)

def extend : G →ₗ[ℝ] Section (E := V) (M := N) p where
  toFun v x := a.χ x • sectionPullback τ (η v) x
  map_add' v w := by
    funext x
    rw [map_add]
    change a.χ x • _ = a.χ x • sectionPullback τ (η v) x + a.χ x • sectionPullback τ (η w) x
    ext t
    exact smul_add (a.χ x) ((sectionPullback (V := V) τ (η v) x) t) ((sectionPullback (V := V) τ (η w) x) t)
  map_smul' r v := by
    funext x
    rw [map_smul]
    change a.χ x • _ = r • a.χ x • sectionPullback τ (η v) x
    ext t
    exact smul_comm (a.χ x) r ((sectionPullback (V := V) τ (η v) x) t)

theorem germ (v : G) (hx : x ∈ K) :
    ∀ᶠ z in 𝓝 x, a.extend τ η v z = sectionPullback τ (η v) z := by
  filter_upwards [a.one x hx] with z hz
  change a.χ z • sectionPullback τ (η v) z = _
  rw [hz,one_smul]

theorem coordinate_germ (v : G)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hy : y ∈ c.target) (hx : τ (c.symm y) ∈ d.source)
    (ho : IsOpen U) (hu : c.symm y ∈ U) (ht : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ U)
    (hk : c.symm y ∈ K) :
    coordinate c (a.extend τ η v) =ᶠ[𝓝 y]
      FormPullback.pullback (d ∘ τ ∘ c.symm) (coordinate d (η v)) := by
  refine EventuallyEq.trans ?_ (coordinate_pullback_germ (η v) hc hd hy hx ho hu ht)
  filter_upwards [(c.continuousAt_symm hy).eventually (a.one _ hk)] with z hz
  change a.χ (c.symm z) • coordinate c (sectionPullback τ (η v)) z = _
  rw [hz,one_smul]

theorem coordinate_smooth (v : G)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (ho : IsOpen U) (ht : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ U)
    (hη : ∀ m : M, ∃ d : OpenPartialHomeomorph M E,
      d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M ∧ m ∈ d.source ∧
        ContDiffOn ℝ ∞ (coordinate d (η v)) d.target) :
    ContDiffOn ℝ ∞ (coordinate c (a.extend τ η v)) c.target := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have he (w : V) : coordinate c (a.extend τ η v) w =
      a.χ (c.symm w) • coordinate c (sectionPullback τ (η v)) w := rfl
  by_cases hu : c.symm z ∈ U
  · obtain ⟨d,hd,hx,hs⟩ := hη (τ (c.symm z))
    have hi := pullback_chart_smooth hc hd hz hx (ht.contMDiffAt (ho.mem_nhds hu))
    have hd' := hs.contDiffAt (d.open_target.mem_nhds (d.map_source hx))
    have hp := (FormPullback.pullback_contDiffAt _ _ hi hd').congr_of_eventuallyEq
      (coordinate_pullback_germ (η v) hc hd hz hx ho hu ht)
    have ha : ContDiffOn ℝ ∞ (a.χ ∘ c.symm) c.target :=
      contMDiffOn_iff_contDiffOn.mp (a.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))
    rw [funext he]
    exact (ha.contDiffAt (c.open_target.mem_nhds hz)).smul hp
  · refine (contDiffAt_const (c := (0 : V [⋀^Fin p]→L[ℝ] ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(c.continuousAt_symm hz).eventually (a.zero _ hu)] with w hw
    rw [he,hw]
    ext t
    rw [ContinuousAlternatingMap.smul_apply,zero_smul]
    rfl

end Cutoff
end ANNS.ManifoldFormMaps
#print axioms ANNS.ManifoldFormMaps.coordinate_pullback_at
#print axioms ANNS.ManifoldFormMaps.coordinate_pullback_germ
#print axioms ANNS.ManifoldFormMaps.pullback_chart_smooth
#print axioms ANNS.ManifoldFormMaps.Cutoff.exists_cutoff
#print axioms ANNS.ManifoldFormMaps.Cutoff.extend
#print axioms ANNS.ManifoldFormMaps.Cutoff.germ
#print axioms ANNS.ManifoldFormMaps.Cutoff.coordinate_germ
#print axioms ANNS.ManifoldFormMaps.Cutoff.coordinate_smooth
