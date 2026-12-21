import SliceLocusProductsChart

/-! # Open product charts on the selected component of the slice -/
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

variable [T2Space Y] [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}
    (h : IsTransverse i bx D.s)

include h in
def diskParam (q : H n × ℂ) : branch i D.s v :=
  if hq : q ∈ S.diskTarget j v then ⟨S.diskMap j v q,(S.disk_write j v h hq).2.1⟩
  else ⟨_,h.mem_branch v (S.g j)⟩

theorem diskParam_val {q : H n × ℂ} (hq : q ∈ S.diskTarget j v) :
    (S.diskParam j v h q).val = S.diskMap j v q := by
  rw [diskParam,dite_eq_left hq]

include h in
/-- No rank hypothesis away from the base is needed for these product charts. -/
def diskChart : OpenPartialHomeomorph (branch i D.s v) (H n × ℂ) where
  toFun y := S.diskCoord j y.val
  invFun := S.diskParam j v h
  source := Subtype.val ⁻¹' (S.domain j : Set X)
  target := S.diskTarget j v
  map_source' y hy := (S.disk_read j v hy (branch_subset i D.s v y.property)).1
  map_target' q hq := by
    change (S.diskParam j v h q).val ∈ S.domain j
    rw [S.diskParam_val j v h hq]
    exact (S.disk_write j v h hq).1
  left_inv' y hy := by
    obtain ⟨hq,he⟩ := S.disk_read j v hy (branch_subset i D.s v y.property)
    exact Subtype.ext ((S.diskParam_val j v h hq).trans he)
  right_inv' q hq :=
    (congrArg (S.diskCoord j) (S.diskParam_val j v h hq)).trans (S.disk_write j v h hq).2.2.1
  open_source := (S.domain j).isOpen.preimage continuous_subtypeVal
  open_target := by
    rw [diskTarget,(S.prod j).middle_ball]
    exact isOpen_ball.prod isOpen_ball
  continuousOn_toFun := by
    have hc : ContinuousOn (S.diskCoord j) (S.domain j : Set X) :=
      fun _ hx => (S.disk_coord_analytic j hx).continuousAt.continuousWithinAt
    exact hc.comp continuous_subtypeVal.continuousOn (fun _ hy => hy)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : ContinuousOn (S.diskMap j v) (S.diskTarget j v) :=
      fun _ hq => (S.disk_write j v h hq).2.2.2.1.continuousWithinAt
    exact hc.congr (fun _ hq => S.diskParam_val j v h hq)

theorem diskChart_trace (y : Y) :
    (⟨i.val.base y,h.mem_branch v y⟩ : branch i D.s v) ∈ (S.diskChart j v h).source ↔
      y ∈ S.base j := S.domain_trace j y

theorem diskChart_covers (y : Y) :
    ∃ j, (⟨i.val.base y,h.mem_branch v y⟩ : branch i D.s v) ∈ (S.diskChart j v h).source := by
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp
    (show y ∈ ⨆ k, S.base k from S.middle_cov.symm ▸ (show y ∈ (⊤ : Opens Y) from trivial))
  exact ⟨k,(S.diskChart_trace k v h y).mpr hk⟩

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.diskParam_val
#print axioms KT3.CI.Selection.diskChart
#print axioms KT3.CI.Selection.diskChart_trace
#print axioms KT3.CI.Selection.diskChart_covers
