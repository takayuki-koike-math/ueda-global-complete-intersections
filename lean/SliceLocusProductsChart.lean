import SliceLocusProductsBranch

/-! # Exact products for the selected slice and extension past their closures -/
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

def diskTarget : Set (H n × ℂ) :=
  ((S.prod j).d '' (S.base j : Set Y)) ×ˢ ball 0 (S.diskRadius v)

theorem disk_read (hx : x ∈ S.domain j) (hl : x ∈ locus D.s v) :
    S.diskCoord j x ∈ S.diskTarget j v ∧ S.diskMap j v (S.diskCoord j x) = x := by
  let P := S.prod j
  have hw : D.w (S.g j) x = D.w (S.g j) x 0 • ray v :=
    (on_ray v _).mp ((mem_locus D.s v (D.frame (S.g j)) (x := x) (S.in_frame j hx)).mp hl)
  have hc : (Slice.first n (r+1) (P.c x),D.w (S.g j) x) ∈
      (P.d '' (S.base j : Set Y)) ×ˢ ball (0 : H (r+1)) S.R := by
    rw [← S.equations j]
    exact ⟨x,hx,rfl⟩
  refine ⟨⟨hc.1,(ray_in_ball v).mp ?_⟩,S.disk_inverse j v (P.domain_src (S.width j) hx) rfl hw⟩
  change D.w (S.g j) x 0 • ray v ∈ ball (0 : H (r+1)) S.R
  rw [← hw]
  exact hc.2

theorem disk_coord_analytic (hx : x ∈ S.domain j) : AX.Good (S.diskCoord j) x := by
  have hc := Atlas.good_chart (S.prod j).ambient ((S.prod j).domain_src (S.width j) hx)
  exact (((Slice.first n (r+1)).analyticAt _).comp hc).prod (D.good (S.in_frame j hx) 0)

variable [T2Space Y] [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}

theorem disk_write (h : IsTransverse i bx D.s) {q : H n × ℂ} (hq : q ∈ S.diskTarget j v) :
    S.diskMap j v q ∈ S.domain j ∧ S.diskMap j v q ∈ branch i D.s v ∧
      S.diskCoord j (S.diskMap j v q) = q ∧ ContinuousAt (S.diskMap j v) q ∧
      AnalyticAt ℂ ((S.prod j).c ∘ S.diskMap j v) q := by
  have hz : q.1 ∈ (S.prod j).d '' (S.large j : Set Y) :=
    image_mono (subset_closure.trans (S.small j)) hq.1
  have ht : q.2 ∈ ball (0 : ℂ) ((S.prod j).box.r / ‖ray v‖) :=
    ball_subset_ball (div_le_div_of_nonneg_right (S.width j).le (ray_pos v).le) hq.2
  exact ⟨S.disk_domain j v hq.1 hq.2,S.disk_branch j v h hz ht,
    (S.disk_data j v hz ht).2.1,S.disk_analytic j v q (S.disk_extension j v hz ht).2.1⟩

/-- The selected chart cuts the full branch out as a product, with
inverse given by the original ambient chart on the specified ray. -/
theorem disk_image (h : IsTransverse i bx D.s) :
    S.diskCoord j '' ((S.domain j : Set X) ∩ branch i D.s v) = S.diskTarget j v := by
  ext q
  constructor
  · rintro ⟨x,⟨hx,hb⟩,rfl⟩
    exact (S.disk_read j v hx (branch_subset i D.s v hb)).1
  intro hq
  obtain ⟨hx,hb,he,_⟩ := S.disk_write j v h hq
  exact ⟨_,⟨hx,hb⟩,he⟩

theorem disk_closure (h : IsTransverse i bx D.s) :
    ∃ ρ : ℝ, S.diskRadius v < ρ ∧ ∀ j : Fin S.count,
      ∀ q ∈ closure ((S.prod j).d '' (S.base j : Set Y)) ×ˢ closedBall (0 : ℂ) ρ,
        S.diskMap j v q ∈ (S.prod j).extensionDomain ∧
        S.diskMap j v q ∈ branch i D.s v ∧
        S.diskCoord j (S.diskMap j v q) = q ∧ ContinuousAt (S.diskMap j v) q ∧
        AnalyticAt ℂ ((S.prod j).c ∘ S.diskMap j v) q := by
  obtain ⟨ρ,hρ,he⟩ := S.disk_margin v
  refine ⟨ρ,hρ,?_⟩
  rintro k q ⟨hz,ht⟩
  have hz' : q.1 ∈ (S.prod k).d '' (S.large k : Set Y) := by
    rw [(S.prod k).middle_ball] at hz
    rw [(S.prod k).outer_ball]
    exact closedBall_subset_ball (half_lt_self (S.prod k).box.pos)
      (closure_ball_subset_closedBall hz)
  have ht' := closedBall_subset_ball (he k) ht
  obtain ⟨hx,hs,_⟩ := S.disk_extension k v hz' ht'
  exact ⟨hx,S.disk_branch k v h hz' ht',(S.disk_data k v hz' ht').2.1,
    S.disk_analytic k v q hs⟩

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.disk_read
#print axioms KT3.CI.Selection.disk_coord_analytic
#print axioms KT3.CI.Selection.disk_write
#print axioms KT3.CI.Selection.disk_image
#print axioms KT3.CI.Selection.disk_closure
