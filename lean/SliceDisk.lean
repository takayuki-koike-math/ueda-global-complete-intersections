import SliceAtlasBranch
import SliceLocusRank
import SliceInfinite

/-! # A transverse disk through every point of Y for every direction -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

def ray (v : H r) : H (r+1) := Fin.cons 1 v

@[simp] theorem ray_zero (v : H r) : ray v 0 = 1 := by simp [ray]
@[simp] theorem ray_succ (v : H r) (j : Fin r) : ray v j.succ = v j := by simp [ray]

theorem on_ray (v : H r) (u : H (r+1)) :
    (∀ j : Fin r, u j.succ = v j * u 0) ↔ u = u 0 • ray v := by
  constructor
  · intro he
    funext t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp
    · simp only [he,Pi.smul_apply,smul_eq_mul,ray_succ,mul_comm]
  · intro h j
    exact (congrFun h j.succ).trans (by simp [mul_comm])

variable [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}

theorem near_component {N m : ℕ} (i : A.object ⟶ AX.object) (bx : AX.Pure N)
    (s : Fin (r+1) → Frame.sec M ⊤) (v : H r) (e : Frame M W) (hp : i.val.base p ∈ W)
    (hy : i.val.base p ∈ branch i s v) (hd : N = m+r)
    (hr : Function.Surjective (fderiv ℂ (constraints s v e ∘ (bx.coord (i.val.base p)).symm)
      (bx.coord (i.val.base p) (i.val.base p)))) :
    ∀ᶠ z in 𝓝 (i.val.base p), z ∈ branch i s v ↔ z ∈ locus s v := by
  subst N
  exact regular_near_branch i bx s v e hp hy hr

/-- An analytic germ in X lying in the component through Y, with a prescribed
value of all components of the section. Only regularity at the center is used. -/
theorem IsTransverse.disk (h : IsTransverse i bx s) (v : H r)
    (e : Frame M W) (hp : i.val.base p ∈ W) :
    ∃ f : H 1 → X, f 0 = i.val.base p ∧ (Atlas.plain 1).RegularAt AX f 0 ∧
      ∀ᶠ t in 𝓝 0, f t ∈ branch i s v ∧ f t ∈ W ∧ components s e (f t) = t 0 • ray v := by
  let x : X := i.val.base p
  have hh := h.at_frame p e hp
  obtain ⟨c,hc,hx,hs,hz,he⟩ := LocalChoice.vector_chart bx (W.isOpen.mem_nhds hp)
    (components_good s e hp) hh.1 hh.2
  let g (t : H 1) := (Slice.blocks n (r+1)).symm (0,t 0 • ray v)
  have hg : AnalyticAt ℂ g 0 :=
    ((Slice.blocks n (r+1)).symm.analyticAt _).comp
      (analyticAt_const.prod (((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _).smul analyticAt_const))
  have eg : g 0 = c x := by simp [g,x,hz]
  have ht : g 0 ∈ c.target := eg.symm ▸ c.map_source hx
  let f := c.symm ∘ g
  have ef : f 0 = x := (congrArg c.symm eg).trans (c.left_inv hx)
  have hf : ContinuousAt f 0 := (c.continuousAt_symm ht).comp hg.continuousAt
  have hy : f 0 ∈ c.source := ef.symm ▸ hx
  refine ⟨f,ef,(Atlas.regularAt_iff hc hy).mpr ⟨hf,?_⟩,?_⟩
  · intro l
    have eq : (fun t => c (f t) l) =ᶠ[𝓝 0] fun t => g t l := by
      filter_upwards [hg.continuousAt.eventually (c.open_target.eventually_mem ht)]
        with t hgt using congrFun (c.right_inv hgt) l
    have ha : AnalyticAt ℂ (fun t => g t l) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+(r+1)) => ℂ) l).analyticAt _ |>.comp hg
    exact (show (Atlas.plain 1).Good (fun t => g t l) 0 from ha).congr eq.symm
  · have hb := near_component (m := n+1) i bx s v e hp (h.mem_branch v p) (by omega)
      (h.slice_surjective v p e hp)
    have ht' : Tendsto f (𝓝 0) (𝓝 x) := ef ▸ hf.tendsto
    filter_upwards [hg.continuousAt.eventually (c.open_target.eventually_mem ht),
      ht'.eventually hb] with t hgt hbr
    have hft := c.map_target hgt
    have hw : components s e (f t) = t 0 • ray v := by
      refine (he _ hft).symm.trans ?_
      change ((Slice.blocks n (r+1)) (c (c.symm (g t)))).2 = _
      rw [c.right_inv hgt]
      exact congrArg Prod.snd ((Slice.blocks n (r+1)).apply_symm_apply _)
    refine ⟨hbr.mpr ((KT3.CI.mem_locus s v e (x := f t) (hs hft)).mpr ?_),hs hft,hw⟩
    intro j
    rw [hw]
    simp [mul_comm]

end
end KT3.CI
#print axioms KT3.CI.on_ray
#print axioms KT3.CI.near_component
#print axioms KT3.CI.IsTransverse.disk
