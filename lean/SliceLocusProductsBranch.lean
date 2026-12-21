import SliceLocusProducts

/-! # The selected disks lie in the component containing the base -/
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

theorem disk_analytic (q : H n × ℂ)
    (ht : (Slice.blocks n (r+1)).symm (q.1,q.2 • ray v) ∈ (S.prod j).c.target) :
    ContinuousAt (S.diskMap j v) q ∧
    AnalyticAt ℂ ((S.prod j).c ∘ S.diskMap j v) q := by
  let c := (S.prod j).c
  let f := fun p : H n × ℂ => (Slice.blocks n (r+1)).symm (p.1,p.2 • ray v)
  have hf : AnalyticAt ℂ f q :=
    ((Slice.blocks n (r+1)).symm.analyticAt _).comp
      (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const))
  have ht' : f q ∈ c.target := ht
  refine ⟨(c.continuousAt_symm ht').comp hf.continuousAt,hf.congr ?_⟩
  filter_upwards [hf.continuousAt.eventually (c.open_target.eventually_mem ht)] with p hp
  exact (c.right_inv hp).symm

theorem disk_data (hz : z ∈ (S.prod j).d '' (S.large j : Set Y))
    (ht : t ∈ ball (0 : ℂ) ((S.prod j).box.r / ‖ray v‖)) :
    let x := S.diskMap j v (z,t)
    D.w (S.g j) x = t • ray v ∧ S.diskCoord j x = (z,t) ∧ x ∈ locus D.s v := by
  intro x
  let P := S.prod j
  obtain ⟨hx,hs,he⟩ := S.disk_extension j v hz ht
  have hu : x ∈ P.c.source := P.c.map_target hs
  have hw : D.w (S.g j) x = t • ray v :=
    (P.last x hu).symm.trans (congrArg Prod.snd he)
  have he' : Slice.first n (r+1) (P.c x) = z := congrArg Prod.fst he
  refine ⟨hw,Prod.ext he' ?_,?_⟩
  · change D.w (S.g j) x 0 = t
    rw [hw,Pi.smul_apply,smul_eq_mul,ray_zero,mul_one]
  · apply (mem_locus D.s v (D.frame (S.g j)) (x := x) (P.extension_le hx).1).mpr
    intro k
    change D.w (S.g j) x k.succ = v k * D.w (S.g j) x 0
    rw [hw]
    simp [mul_comm]

variable [T2Space Y]

theorem disk_center (hp : p ∈ S.large j) :
    S.diskMap j v ((S.prod j).d p,0) = i.val.base p := by
  obtain ⟨hx,_,he⟩ := (S.prod j).trace hp
  apply S.disk_inverse j v hx (congrArg Prod.fst he)
  rw [zero_smul]
  exact ((S.prod j).last _ hx).symm.trans (congrArg Prod.snd he)

variable [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}

/-- One disk path joins each point to the original base, even for a
direction with singularities elsewhere. -/
theorem disk_branch (h : IsTransverse i bx D.s)
    (hz : z ∈ (S.prod j).d '' (S.large j : Set Y))
    (ht : t ∈ ball (0 : ℂ) ((S.prod j).box.r / ‖ray v‖)) :
    S.diskMap j v (z,t) ∈ branch i D.s v := by
  let R := (S.prod j).box.r / ‖ray v‖
  let f := fun u : ℂ => S.diskMap j v (z,u)
  have hf : ContinuousOn f (ball 0 R) := by
    intro u hu
    have h₁ := (S.disk_extension j v hz hu).2.1
    have h₂ := (S.disk_analytic j v (z,u) h₁).1
    exact (h₂.comp (show ContinuousAt (fun a : ℂ => (z,a)) u from
      continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hc := (convex_ball _ _).isPreconnected.image f hf
  have hl : f '' ball 0 R ⊆ locus D.s v := by
    rintro _ ⟨u,hu,rfl⟩
    exact (S.disk_data j v hz hu).2.2
  obtain ⟨y,hy,rfl⟩ := hz
  have h₀ : i.val.base y ∈ f '' ball 0 R :=
    ⟨0,mem_ball_self (div_pos (S.prod j).box.pos (ray_pos v)),S.disk_center j v hy⟩
  rw [branch,connectedComponentIn_eq (h.mem_branch v y)]
  exact hc.subset_connectedComponentIn h₀ hl ⟨t,ht,rfl⟩

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.disk_analytic
#print axioms KT3.CI.Selection.disk_data
#print axioms KT3.CI.Selection.disk_center
#print axioms KT3.CI.Selection.disk_branch
