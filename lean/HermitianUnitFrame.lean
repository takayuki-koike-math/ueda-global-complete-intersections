module

public import ANNS.ChapterIII.VolumeOverlap
public import ANNS.ChapterIII.RealAlternatingBasis
public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterI.OrientedTopFormIntegral

/-! A top form evaluated in a frame of unit Hermitian volume is independent
of the choice of holomorphic coordinates. Only the first vector is rescaled. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 7800

namespace ANNS.ChapterIII.ComplexGeometry.HodgeVolume
open ComplexTangent Bidegree
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b)

def pairedBase (q : ℕ) : Module.Basis (Fin (2*(q+1))) ℝ (H (q+1)) :=
  (Frame.pairedBasis (q+1)).reindex (finCongr (Nat.mul_comm 2 (q+1))).symm

theorem pairedBase_apply (l : Fin (2*(q+1))) :
    pairedBase q l = Frame.paired (q+1) (finCongr (Nat.mul_comm 2 (q+1)) l) := by
  rw [pairedBase,Module.Basis.reindex_apply,Frame.pairedBasis_apply]
  rfl

def unitFrame (p y : X) : Fin (2*(q+1)) → H (q+1) :=
  Matrix.vecCons ((factor g (b.coord p) (b.coord p y))⁻¹ • pairedBase q 0)
    (fun j : Fin (2*q+1) => pairedBase q j.succ)

theorem unitFrame_apply (p y : X) (l : Fin (2*(q+1))) :
    unitFrame g p y l =
      (if l.val = 0 then (factor g (b.coord p) (b.coord p y))⁻¹ else 1) •
      Frame.paired (q+1) (finCongr (Nat.mul_comm 2 (q+1)) l) := by
  rw [← pairedBase_apply]
  change Fin (2*q+1+1) at l
  cases l using Fin.cases with
  | zero => rfl
  | succ j => simp [unitFrame]

theorem unitFrame_eval (p y : X) (α : (H (q+1)) [⋀^Fin (2*(q+1))]→L[ℝ] ℂ) :
    α (unitFrame g p y) = (factor g (b.coord p) (b.coord p y))⁻¹ • α (pairedBase q) := by
  let L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := H (q+1))
    (F := ℂ) (n := 2*q+1)).toContinuousLinearMap α
  have he : Matrix.vecCons (pairedBase q 0) (fun j : Fin (2*q+1) => pairedBase q j.succ)
      = (pairedBase q : Fin (2*(q+1)) → H (q+1)) := by
    funext j
    cases j using Fin.cases <;> rfl
  change L ((factor g (b.coord p) (b.coord p y))⁻¹ • pairedBase q 0)
    (fun j : Fin (2*q+1) => pairedBase q j.succ) = _
  rw [map_smul,ContinuousAlternatingMap.smul_apply]
  exact congrArg ((factor g (b.coord p) (b.coord p y))⁻¹ • ·) (congrArg α he)

theorem unitFrame_change {p r y : X}
    (hp : y ∈ (b.coord p).source) (hr : y ∈ (b.coord r).source)
    (α : (H (q+1)) [⋀^Fin (2*(q+1))]→L[ℝ] ℂ) :
    α (fderiv ℝ (b.coord r ∘ (b.coord p).symm) (b.coord p y) ∘ unitFrame g p y) =
      α (unitFrame g r y) := by
  let c := b.coord p
  let d := b.coord r
  have hz : c y ∈ (c.symm.trans d).source := by
    refine ⟨c.map_source hp,?_⟩
    change c.symm (c y) ∈ d.source
    rwa [c.left_inv hp]
  let T := fderiv ℝ (d ∘ c.symm) (c y)
  have hT : 0 < T.det := b.orientation p r hz
  have h := factor_change g (b.admitted p) (b.admitted r) hz
  change factor g c (c y) = |T.det| * factor g d (d (c.symm (c y))) at h
  rw [abs_of_pos hT,c.left_inv hp] at h
  have hd : α (T ∘ pairedBase q) = T.det • α (pairedBase q) :=
    OrientedTopForm.pullback_coefficient (pairedBase q) α.toAlternatingMap T.toLinearMap
  change α.compContinuousLinearMap T (unitFrame g p y) = _
  rw [unitFrame_eval,unitFrame_eval]
  change (factor g c (c y))⁻¹ • α (T ∘ pairedBase q) = _
  rw [hd,smul_smul,h,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hT.ne',mul_one]

end ANNS.ChapterIII.ComplexGeometry.HodgeVolume

#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.unitFrame_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.unitFrame_eval
#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.unitFrame_change
