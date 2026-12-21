import SliceDisk

/-! # A simple zero on the connected slice -/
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

theorem disk_rank {m : ℕ} (bs : B.Pure m) (w : Z → H 1) (hw : B.Good w z)
    (g : H 1 → Z) (hg : (Atlas.plain 1).RegularAt B g 0) (hz : g 0 = z)
    (he : ∀ᶠ t in 𝓝 0, w (g t) = t) :
    Function.Surjective (fderiv ℂ (w ∘ (bs.coord z).symm) (bs.coord z z)) := by
  let c := bs.coord z
  have hy : g 0 ∈ c.source := hz.symm ▸ bs.mem z
  have ha : AnalyticAt ℂ (c ∘ g) 0 :=
    (Atlas.good_chart (bs.admitted z) hy).comp hg
  have hb : AnalyticAt ℂ (w ∘ c.symm) ((c ∘ g) 0) := by
    rw [Function.comp_apply,hz]
    exact (Atlas.good_iff (bs.admitted z) (bs.mem z)).mp hw
  have h₁ : ((w ∘ c.symm) ∘ (c ∘ g)) =ᶠ[𝓝 0] id := by
    filter_upwards [he,((Atlas.regularAt_iff (bs.admitted z) hy).mp hg).1.eventually
      (c.open_source.eventually_mem hy)] with t ht ht'
    exact (congrArg w (c.left_inv ht')).trans ht
  have h₂ := h₁.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hb.differentiableAt ha.differentiableAt,Function.comp_apply,hz,
    fderiv_id] at h₂
  intro t
  exact ⟨fderiv ℂ (c ∘ g) 0 t,DFunLike.congr_fun h₂ t⟩

variable [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}

theorem IsTransverse.on_branch (h : IsTransverse i bx s) (v : H r)
    (H' : IsSubmanifold AX (branch i s v)) (bs : H'.atlas.Pure (n+1)) :
    IsTransverse (X := TopCat.of (branch i s v)) (AX := H'.atlas)
      (sliceLift H' i (h.mem_branch v)) bs (pullFirst (Z := TopCat.of (branch i s v)) (B := H'.atlas) H'.inclusionMap s) := by
  intro p
  let b := H'.inclusionMap
  let y : branch i s v := ⟨_,h.mem_branch v p⟩
  obtain ⟨W,e,hp,h0,_⟩ := h p
  obtain ⟨f,ef,hf,hm⟩ := h.disk v e hp
  let g (t : H 1) : branch i s v := if ht : f t ∈ branch i s v then ⟨f t,ht⟩ else y
  have eg : (Subtype.val ∘ g) =ᶠ[𝓝 0] f := by
    filter_upwards [hm] with t ht
    simp only [Function.comp_apply,g,dite_eq_left ht.1]
  have hg : (Atlas.plain 1).RegularAt H'.atlas g 0 :=
    (H'.regularAt_iff g 0).mpr (hf.congr eg.symm)
  have hgy : g 0 = y := Subtype.ext (eg.eq_of_nhds.trans ef)
  let a := FlatIdeal.along (Y := TopCat.of (branch i s v)) (A := H'.atlas) b e
  let w := components (pullFirst (Z := TopCat.of (branch i s v)) (B := H'.atlas) b s) a
  refine ⟨_,a,hp,?_,disk_rank (Z := TopCat.of (branch i s v)) (B := H'.atlas)
    (z := y) bs w (components_good _ a hp) g hg hgy ?_⟩
  · funext t
    exact (first_eval (Z := TopCat.of (branch i s v)) (B := H'.atlas) b s e (z := y) hp t).trans (congrFun h0 0)
  · filter_upwards [hm,eg] with t ht ht'
    have ht'' : b.val.base (g t) = f t := ht'
    funext l
    refine (first_eval (Z := TopCat.of (branch i s v)) (B := H'.atlas) b s e (z := g t) (ht''.symm ▸ ht.2.1) l).trans ?_
    rw [ht'',ht.2.2,Pi.smul_apply,smul_eq_mul,ray_zero,mul_one]
    exact congrArg t (Subsingleton.elim _ _)

end
end KT3.CI
#print axioms KT3.CI.disk_rank
#print axioms KT3.CI.IsTransverse.on_branch
