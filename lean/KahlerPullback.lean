import KahlerPull
import ScalarPull
import ANNS.ChapterIII.AtlasMorphism

/-! # Hodge compatibility from the ordinary cotangent pullback rule -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame
open AnalyticGeometry.Picard (O)
open KT3.IdealSequence KT3.DolbeaultPull
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

namespace KT3.KahlerOne
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
   (i : A.object ⟶ AX.object)

theorem read_function (U : Opens X) (s : (O AX.object).obj.obj (op U))
    (a : (Forms AX).Display) {x : X} (ha : x ∈ a.base) (hu : x ∈ U) :
    DolbeaultPull.read (encodeFunction (AX := AX) U s) a x =
      (show AX.functions.ring U from s).val ⟨x,hu⟩ • (1 : Bidegree.Alg a.dim) := by
  let u := (ProductBundle.lineIso AX).inv.val.app (op U) s
  have hl : ProductBundle.coefficient AX U u = s :=
    (ProductBundle.coefficient AX U).apply_symm_apply s
  have hc := ProductBundle.coefficient_apply (A := AX) u ⟨x,hu⟩
  rw [hl] at hc
  rw [DolbeaultPull.read,encodeFunction,(Forms AX).sectionKernel_eval _ (standard a) ha hu]
  change ((Forms AX).localFrame ()).read x _ 0 • _ = _
  rw [(Forms AX).read_localFrame (i := ()) (show x ∈ (Forms AX).U () from trivial),ProductBundle.read,hc]
  rfl

def actual : Pull (base i) AX A := canonical (f := base i) (Atlas.regular_of_morphism i)

theorem on_functions : (actual i).OnFunctions (restriction i) := by
  intro U s
  apply read_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := (Forms AX).displays_cover (base i y)
  have h := pull_at (f := base i) (Atlas.regular_of_morphism i)
    (encodeFunction (AX := AX) U s) a b y ha hb hy
  refine h.trans ?_
  rw [read_function U s b hb hy, map_smul, map_one, read_function _ _ a ha hy]
  congr 1
  exact (Atlas.pullback i U s ⟨y,hy⟩).symm

theorem conjugate_read {p q : ℕ} {U : Opens X} (v : (Forms AX).Form U p q)
    (a : (Forms AX).Display) {x : X} (ha : x ∈ a.base) (hu : x ∈ U) :
    DolbeaultPull.read ((IsUnitaryFlat.scalarPartners AX).metricDual (metric AX) v) a x =
      barAlg _ (DolbeaultPull.read v a x) := by
  let b := standard a
  let B := IsUnitaryFlat.scalarPartners AX
  have he : (B.display b).coefficient b 0 0 x = 1 := by
    change (B.frame b.frame).read x (b.frame.write x (Pi.single 0 1)) 0 = 1
    rw [B.frame_read b.frame (b.valid ha)]
    change ((Forms AX).localFrame ()).write x (Pi.single 0 1) 0 *
      ((Forms AX).localFrame ()).write x (Pi.single 0 1) 0 = 1
    rw [(Forms AX).write_localFrame (i := ()) (show x ∈ (Forms AX).U () from trivial)]
    simp [ProductBundle.write]
  have ho : (metric AX).form x (b.basisVector x 0) (b.basisVector x 0) = 1 := by
    rw [(IsUnitaryFlat.trivial AX 1).orthonormal () (show x ∈ (Forms AX).U () from trivial)]
    have h : x ∈ (Forms AX).U () := trivial
    change OneOne.h 1 ((Forms AX).read () x (((Forms AX).localFrame ()).write x (Pi.single 0 1)))
      ((Forms AX).read () x (((Forms AX).localFrame ()).write x (Pi.single 0 1))) = _
    rw [(Forms AX).write_localFrame h,(Forms AX).read_write h,OneOne.h_matrix,Matrix.one_mulVec]
    simp [dotProduct]
  have h := B.metricDual_frame (metric AX) v b ha hu 0
  rw [Form.point_change _ (B.display b) b ha ha hu,Fin.sum_univ_one,he,one_smul,
    Partners.lower,Fin.sum_univ_one,ho,one_smul] at h
  change Bidegree.back (Jacobian.hol (b.coords b) (b.e x)) _ = _ at h
  rw [b.coords_self ha,back_one] at h
  exact h

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {bx : AX.Pure n} {by' : A.Pure m}
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)
  (res : HolOne bx →ₗ[ℂ] HolOne by')

theorem compat_of_pull (h : ∀ u, Pulls (base i) (cycle bx u).val (cycle by' (res u)).val)
    (u : HolOne bx) :
    holLinear i (conjugate gx hx u) = conjugate gy hy (res u) := by
  refine compat gx hx gy hy i res (actual i) (on_functions i) ?_ u
  intro v
  apply read_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := (Forms AX).displays_cover (base i y)
  refine (pull_at (f := base i) (Atlas.regular_of_morphism i) (antiForm bx v) a b y ha hb hy).trans ?_
  rw [antiForm,antiForm,conjugate_read _ b hb hy, conjugate_read _ a ha hy,
    back_bar, h v a b y ha hb hy]

/-- The pullback on holomorphic cotangent sections, through the kernel
of dbar in degree (1,0). -/
def sections (bx : AX.Pure n) (by' : A.Pure m) : HolOne bx →ₗ[ℂ] HolOne by' :=
  let hf := Atlas.regular_of_morphism i
  let t := ANNS.NonnegativeCohomology.cohomologyMap ((Forms AX).dbar ⊤ 1)
    (fun _ v ↦ (Forms AX).dbar_square v) ((Forms A).dbar ⊤ 1)
    (fun _ v ↦ (Forms A).dbar_square v)
    (pull (f := base i) hf ⊤ 1) (fun _ s ↦ pull_dbar (f := base i) hf s) 0
  (Hodge.DeRham.oneFormSections by').toLinearMap.comp
    (t.comp (Hodge.DeRham.oneFormSections bx).symm.toLinearMap)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
theorem sections_pull (bx : AX.Pure n) (by' : A.Pure m) (u : HolOne bx) :
    Pulls (base i) (cycle bx u).val (cycle by' (sections i bx by' u)).val := by
  let hf := Atlas.regular_of_morphism i
  let t := ANNS.NonnegativeCohomology.cohomologyMap ((Forms AX).dbar ⊤ 1)
    (fun _ v ↦ (Forms AX).dbar_square v) ((Forms A).dbar ⊤ 1)
    (fun _ v ↦ (Forms A).dbar_square v)
    (pull (f := base i) hf ⊤ 1) (fun _ s ↦ pull_dbar (f := base i) hf s) 0
  change Pulls _ _ (cycle by' (Hodge.DeRham.oneFormSections by'
    (t ((Hodge.DeRham.oneFormSections bx).symm u)))).val
  rw [cycle,cycle,LinearEquiv.symm_apply_apply]
  exact pull_at (f := base i) hf (cycle bx u).val

theorem compat_sections (u : HolOne bx) :
    holLinear i (conjugate gx hx u) = conjugate gy hy (sections i bx by' u) :=
  compat_of_pull i gx hx gy hy (sections i bx by') (sections_pull i bx by') u

end
end KT3.KahlerOne

#print axioms KT3.KahlerOne.compat_of_pull

#print axioms KT3.KahlerOne.compat_sections