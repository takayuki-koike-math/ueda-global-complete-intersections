import ANNS.ChapterIII.HolomorphicImmersion
import ANNS.ChapterIII.BiholomorphicGerm
import ANNS.ChapterIII.SliceCoordinates
import ANNS.ChapterIII.NewCoordinates

/-! # Admitted coordinates on the source of a holomorphic immersion into a slice -/
open CategoryTheory Filter Set
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent

namespace KT3.LocalChoice
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {n r : ℕ}

theorem projected_deriv {f : H n → H (n+r)} {z : H n} (hf : AnalyticAt ℂ f z)
    (hi : Function.Injective (fderiv ℂ f z)) (hz : ∀ᶠ w in 𝓝 z, Slice.last n r (f w) = 0) :
    Function.Bijective (fderiv ℂ (Slice.first n r ∘ f) z) := by
  let g := Slice.first n r ∘ f
  have hg : AnalyticAt ℂ g z := ((Slice.first n r).analyticAt _).comp hf
  have he : f =ᶠ[𝓝 z] Slice.incl n r ∘ g := hz.mono fun _ h => (Slice.incl_first h).symm
  have hj : Function.Injective (fderiv ℂ g z) := by
    intro u v hv
    apply hi
    rw [he.fderiv_eq,fderiv_comp z (Slice.incl n r).differentiableAt hg.differentiableAt,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv]
  exact ⟨hj,LinearMap.surjective_of_injective (f := (fderiv ℂ g z).toLinearMap) hj⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {AX : Atlas X} {A : Atlas Y} {F : Y → X} {p : Y}

theorem immersion_axis (hi : A.ImmersionAt AX F p)
    {b : OpenPartialHomeomorph Y (H n)} (hb : A.Admits ⟨n,b⟩) (hb' : p ∈ b.source)
    {c : OpenPartialHomeomorph X (H (n+r))} (hc : AX.Admits ⟨n+r,c⟩)
    (hp : F p ∈ c.source) (hz : ∀ᶠ y in 𝓝 p, Slice.last n r (c (F y)) = 0) :
    ∃ d : OpenPartialHomeomorph Y (H n), A.Admits ⟨n,d⟩ ∧ p ∈ d.source ∧
      ∀ y ∈ d.source, F y ∈ c.source ∧ c (F y) = Slice.incl n r (d y) := by
  let f := c ∘ F ∘ b.symm
  have ha : AnalyticAt ℂ f (b p) := ((Atlas.coordinates hb hc hb' hp).mp hi.1).2
  have hj : Function.Injective (fderiv ℂ f (b p)) :=
    (Atlas.immersionAt_iff hi.1 hb hc hb' hp).mp hi
  let g := Slice.first n r ∘ f
  have hg : AnalyticAt ℂ g (b p) := ((Slice.first n r).analyticAt _).comp ha
  have he : ∀ᶠ w in 𝓝 (b p), Slice.last n r (f w) = 0 := (b.tendsto_symm hb').eventually hz
  have hd := projected_deriv ha hj he
  have hu : ∀ᶠ w in 𝓝 (b p), F (b.symm w) ∈ c.source :=
    (b.tendsto_symm hb').eventually (hi.1.1.eventually (c.open_source.eventually_mem hp))
  obtain ⟨k,D,S,hD,_,hs,_,i⟩ := Biholomorphic.local_inverse hg hd (hu.and he) univ_mem
  refine ⟨b.trans i.homeo,hb.post i.forward i.backward,⟨hb',hD⟩,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := hs (show b y ∈ D from hy.2)
  change F (b.symm (b y)) ∈ c.source at h₁
  change Slice.last n r (c (F (b.symm (b y)))) = 0 at h₂
  rw [b.left_inv hy.1] at h₁ h₂
  refine ⟨h₁,?_⟩
  change c (F y) = Slice.incl n r (Slice.first n r (c (F (b.symm (b y)))))
  rw [b.left_inv hy.1,Slice.incl_first h₂]

end
end KT3.LocalChoice
#print axioms KT3.LocalChoice.projected_deriv
#print axioms KT3.LocalChoice.immersion_axis
