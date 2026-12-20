module

public import NormalPartial
public import ANNS.ChapterIII.AdjunctionMap

/-! # The sign of a transverse derivative along a holomorphic zero section -/
@[expose] public section
noncomputable section
open Function Filter Topology Set
open scoped ContDiff ComplexConjugate Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 300000

namespace ANNS.ChapterIII.ComplexGeometry
open ComplexTangent ANNS.BoxFormStokes ANNS.BoxFormStokes.Polar
open Atlas.Pure

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    (b : A.Pure d) (a : AX.Pure (d+1)) {i : Y → X} (p y : Y) (f : Y × ℂ → X)

def transverseBox : Model (2*d+1) → Model (2*d+1) :=
  pairedCoords d ∘ (fun v : H d × ℂ => a.coord (i p) (f ((b.coord p).symm v.1,v.2))) ∘
    cartesian d

theorem transverse_sign (hi : A.Regular AX i) (hy : y ∈ (b.coord p).source)
    (ha : i y ∈ (a.coord (i p)).source)
    (h0 : ∀ u, f (u,0) = i u) (hc : ContinuousAt (fun z => f (y,z)) 0)
    (L : ℂ →L[ℝ] H (d+1))
    (hv : HasFDerivAt (fun z => a.coord (i y) (f (y,z))) L 0)
    (hd : DifferentiableAt ℝ (transverseBox b a (i := i) p f)
      ((cartesian d).symm (b.coord p y,0)))
    (hp : 0 < (fderiv ℝ (transverseBox b a (i := i) p f)
      ((cartesian d).symm (b.coord p y,0))).det)
    (hneg : ∀ z : ℂ, L z = conj z • L 1) : False := by
  let F (v : H d × ℂ) := a.coord (i p) (f ((b.coord p).symm v.1,v.2))
  have hh : DifferentiableAt ℂ (fun v => F (v,0)) (b.coord p y) := by
    simp only [F,h0]
    exact ((Atlas.coordinates (b.admitted p) (a.admitted (i p)) hy ha).mp (hi y)).2.differentiableAt
  let e := a.coord (i y)
  let c := a.coord (i p)
  let r := e.symm.trans c
  let x := e (i y)
  have hx : x ∈ r.source := by
    refine ⟨e.map_source (a.mem _),?_⟩
    change e.symm (e (i y)) ∈ c.source
    rw [e.left_inv (a.mem _)]
    exact ha
  let M := fderiv ℂ r x
  have hr : HasFDerivAt r (M.restrictScalars ℝ) (e (f (y,0))) := by
    rw [h0]
    exact (((transition (a.admitted (i y)) (a.admitted (i p))).forward _ hx).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hF : HasFDerivAt (fun z => F (b.coord p y,z)) ((M.restrictScalars ℝ).comp L) 0 := by
    apply (hr.comp 0 hv).congr_of_eventuallyEq
    have h : f (y,0) ∈ e.source := by rw [h0]; exact a.mem _
    filter_upwards [hc.eventually (e.open_source.eventually_mem h)] with z hz
    change c (f ((b.coord p).symm (b.coord p y),z)) = c (e.symm (e (f (y,z))))
    rw [(b.coord p).left_inv hy,e.left_inv hz]
  apply vertical_not_conjugate F _ _ hh hF _ hd hp
  intro z
  change M (L z) = conj z • M (L 1)
  rw [hneg z,map_smul]

end ANNS.ChapterIII.ComplexGeometry
#print axioms ANNS.ChapterIII.ComplexGeometry.transverse_sign
