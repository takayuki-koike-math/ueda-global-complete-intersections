import SliceLocusProductsHolomorphic
import ANNS.ChapterIII.ChartFromInverse

/-! # Compatibility of the product coordinates with the induced submanifold atlas -/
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
    (S : Selection D n T) (v : H r)
    [T2Space Y] [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}
    (h : IsTransverse i bx D.s) (H' : IsSubmanifold AX (branch i D.s v))

def diskSplit (n : ℕ) : H (n+1) ≃L[ℂ] H n × ℂ :=
  (Slice.blocks n 1).trans ((ContinuousLinearEquiv.refl ℂ (H n)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ))

def diskAxis (j : Fin S.count) :
    OpenPartialHomeomorph (branch i D.s v) (H (n+1)) :=
  (S.diskChart j v h).transHomeomorph (diskSplit n).symm.toHomeomorph

theorem diskAxis_read (j : Fin S.count) (x : branch i D.s v) :
    Slice.blocks n 1 (S.diskAxis v h j x) =
      (Slice.first n (r+1) ((S.prod j).c x.val),fun _ => D.w (S.g j) x.val 0) := by
  let d := S.diskCoord j x.val
  let e := (ContinuousLinearEquiv.refl ℂ (H n)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)
  exact (Slice.blocks n 1).apply_symm_apply (e.symm d)

theorem diskAxis_admitted (j : Fin S.count) :
    H'.atlas.Admits ⟨n+1,S.diskAxis v h j⟩ := by
  let e := S.diskAxis v h j
  apply Atlas.admits_of_inverse
  · intro x hx
    have hgood : AX.Good (S.diskCoord j) x.val := S.disk_coord_analytic j hx
    exact ((diskSplit n).symm.analyticAt _).comp (hgood.comp (H'.inclusion x))
  · intro q hq
    apply (H'.regularAt_iff _ _).mpr
    have ht : diskSplit n q ∈ (S.diskChart j v h).target := hq
    let p := (e.symm q).val
    have hg : AX.Good (AX.chart p).e p := Atlas.good_chart (AX.admits_chart p) (AX.mem p)
    have ha := S.diskChart_pull j v h ht hg
    refine ⟨continuous_subtypeVal.continuousAt.comp (e.continuousAt_symm hq),?_⟩
    exact ha.comp ((diskSplit n).analyticAt q)

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.diskAxis_read
#print axioms KT3.CI.Selection.diskAxis_admitted
