import SliceDisk
import CICommonRatio
import UedaTypeLinearization.LocalExtension.CompactWidths

/-! # Disk coordinates induced by the selected ambient product charts -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

open Metric
namespace Selection
variable {i : A.object ⟶ AX.object} {D : LineAtlas i (r+1)} {T : Opens X}
    (S : Selection D n T) (j : Fin S.count) (v : H r) {z : H n} {t : ℂ}

theorem ray_pos : 0 < ‖ray v‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := congrFun h 0
  rw [ray_zero,Pi.zero_apply] at he
  exact one_ne_zero he

def diskRadius : ℝ := S.R / ‖ray v‖

theorem diskRadius_pos : 0 < S.diskRadius v := div_pos S.pos (ray_pos v)

theorem ray_in_ball {R : ℝ} :
    t • ray v ∈ ball (0 : H (r+1)) R ↔ t ∈ ball (0 : ℂ) (R / ‖ray v‖) := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,lt_div_iff₀ (ray_pos v)]

def diskMap (q : H n × ℂ) : X :=
  (S.prod j).c.symm ((Slice.blocks n (r+1)).symm (q.1,q.2 • ray v))

def diskCoord (x : X) : H n × ℂ :=
  (Slice.first n (r+1) ((S.prod j).c x),D.w (S.g j) x 0)

theorem disk_inverse (hx : x ∈ (S.prod j).c.source)
    (he : Slice.first n (r+1) ((S.prod j).c x) = z)
    (hw : D.w (S.g j) x = t • ray v) :
    S.diskMap j v (z,t) = x := by
  have h : Slice.blocks n (r+1) ((S.prod j).c x) = (z,t • ray v) :=
    Prod.ext he (((S.prod j).last _ hx).trans hw)
  change (S.prod j).c.symm ((Slice.blocks n (r+1)).symm (z,t • ray v)) = x
  rw [← h,(Slice.blocks n (r+1)).symm_apply_apply,(S.prod j).c.left_inv hx]

theorem disk_domain (hz : z ∈ (S.prod j).d '' (S.base j : Set Y))
    (ht : t ∈ ball (0 : ℂ) (S.diskRadius v)) :
    S.diskMap j v (z,t) ∈ S.domain j := by
  have hp : (z,t • ray v) ∈
      ((S.prod j).d '' (S.base j : Set Y)) ×ˢ ball (0 : H (r+1)) S.R :=
    ⟨hz,(ray_in_ball v).mpr ht⟩
  rw [← S.equations j] at hp
  obtain ⟨x,hx,he⟩ := hp
  obtain ⟨hz',ht'⟩ := Prod.mk.inj he
  rwa [S.disk_inverse j v ((S.prod j).domain_src (S.width j) hx) hz' ht']

theorem disk_extension (hz : z ∈ (S.prod j).d '' (S.large j : Set Y))
    (ht : t ∈ ball (0 : ℂ) ((S.prod j).box.r / ‖ray v‖)) :
    S.diskMap j v (z,t) ∈ (S.prod j).extensionDomain ∧
    (Slice.blocks n (r+1)).symm (z,t • ray v) ∈ (S.prod j).c.target ∧
    Slice.blocks n (r+1) ((S.prod j).c (S.diskMap j v (z,t))) = (z,t • ray v) := by
  let P := S.prod j
  have hp : (z,t • ray v) ∈
      (P.d '' (P.outer : Set Y)) ×ˢ ball (0 : H (r+1)) P.box.r :=
    ⟨hz,(ray_in_ball v).mpr ht⟩
  rw [← P.extension_image] at hp
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hp
  have hs : x ∈ P.c.source := P.box.src (P.box.outer_le le_rfl hx)
  have hw : D.w (S.g j) x = t • ray v := (P.last _ hs).symm.trans (congrArg Prod.snd he)
  rw [S.disk_inverse j v hs (congrArg Prod.fst he) hw]
  refine ⟨hx,?_,he⟩
  rw [← he,(Slice.blocks n (r+1)).symm_apply_apply]
  exact P.c.map_source hs

/-- The disk radius has a common positive enlargement on all selected charts. -/
theorem disk_margin : ∃ ρ : ℝ, S.diskRadius v < ρ ∧
    ∀ j : Fin S.count, ρ < (S.prod j).box.r / ‖ray v‖ := by
  obtain ⟨ε,hε,he⟩ := Ueda.Extension.exists_positive_lt_finite_widths Finset.univ
    (fun j => (S.prod j).box.r - S.R) (fun j _ => sub_pos.mpr (S.width j))
  refine ⟨(S.R + ε) / ‖ray v‖,div_lt_div_of_pos_right (lt_add_of_pos_right _ hε)
    (ray_pos v),fun k => div_lt_div_of_pos_right ?_ (ray_pos v)⟩
  exact add_comm ε S.R ▸ lt_sub_iff_add_lt.mp (he k (Finset.mem_univ _))

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.ray_pos
#print axioms KT3.CI.Selection.diskRadius_pos
#print axioms KT3.CI.Selection.ray_in_ball
#print axioms KT3.CI.Selection.disk_inverse
#print axioms KT3.CI.Selection.disk_domain
#print axioms KT3.CI.Selection.disk_extension
#print axioms KT3.CI.Selection.disk_margin
