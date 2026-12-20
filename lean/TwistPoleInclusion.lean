import TwistPolePoint

/-! # The inclusion is multiplication by the defining equation

Use the point formula on a pure canonical tensor and its dual factor.
Then use the extension formula on all antiholomorphic degrees. The chart
map along the identity has identity Jacobian, so the free antiholomorphic
factor remains unchanged.
-/
open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.SerreRestriction
open ANNS.ChapterIII.ComplexGeometry
open KT3.SerreTube KT3.DolbeaultExt KT3.ResidueStalks KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [T2Space X] {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {U V : Opens X} {x : X}

open TopSlot
open OrderedCech.Comparison.BaseMap

omit [SecondCountableTopology X] [T2Space X] in
private theorem send_scalar {n p : ℕ} {T : Opens (H n)} {f : H n → H n}
    (hf : Substitution f T T) {v : WithFrame.Local T} (hv : v ∈ degree T n p)
    {z : H n} (hz : z ∈ T) (he : f z = z) (hd : Jacobian.hol f z = 1)
    {η : WithFrame.Local T} {r : ℂ} (hη : evaluate T z η = r • topWord n) :
    evaluate T z (TopSlot.send hf η p v) = r • evaluate T z v := by
  have hp := congrArg (evaluate T z) (pack_unpack hv)
  rw [wedge_eval,TopSlot.dz,evaluate_basic,
    show (1 : Scalar T).val z = 1 from one_value hz,one_smul] at hp
  change evaluate T z (hf.pullForm (unpack p v) * η) = _
  rw [wedge_eval,Substitution.pullForm_apply _ _ hz,hd,he,back_one,hη,mul_smul_comm]
  exact congrArg (r • ·) hp

namespace ReadingFrames
variable (F : ReadingFrames hi bx by' x)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E ≃L[ℝ] H F.c.val.dim)

abbrev active : DisplayRead (line AX) E x := ⟨F.c,F.base,L⟩

abbrev regularDisplay := (Partners.evaluation (line AX).data).display F.c.val

abbrev simpleDisplay := ((F.active L).poleDisplay F.e F.h).val

theorem included_point (s : sec (canonical bx) F.c.val.base) :
    Form.point (encodeTwist bx (idealIso hi bx by') F.c.val.base
      ((includePole i bx).val.app (op F.c.val.base) s)) (F.simpleDisplay L) x 0 =
    Atlas.extend (eqn F.r) x • Form.point (encodeTwist bx (iso AX) F.c.val.base s)
      F.regularDisplay x 0 := by
  obtain ⟨t,l,rfl⟩ := canonical_pure bx s
  have he : (includePole i bx).val.app (op F.c.val.base) (pureTensor t l) =
      pureTensor t (F.included l) :=
    pureTensor_second (InternalHom.dualMap (M := sheaf i) (N := trivial AX)
      (defining i).sub.ι) t l
  rw [he,encodeTwist_pure bx (idealIso hi bx by') t _ (F.simpleDisplay L) F.base F.base,
    encodeTwist_pure bx (iso AX) t _ F.regularDisplay F.base F.base,smul_smul]
  exact congrArg (fun c : ℂ => c • topPoint bx t F.c.val.chart ⟨x,F.base⟩) (F.dual_inclusion l)

variable [ConnectedSpace Y]
open LaurentFamily (residueComplex)

theorem inclusion : DisplayRead.Chart.Inclusion (F.active L)
    (residueComplex hi bx by').incl F.e F.h (eqn F.r) := by
  intro W
  let a := F.regularDisplay
  let d := F.simpleDisplay L
  let e := idealIso hi bx by'
  let j := 𝟙 AX.object
  let h := Atlas.regular_of_morphism j
  let t := generator bx (iso AX) a
  let z := a.e x
  let T := a.domain
  let η := (encodeTwist bx e F.c.val.base
    ((includePole i bx).val.app (op F.c.val.base) t)).val ⟨d,le_rfl⟩ 0
  have hη : evaluate T z η = Atlas.extend (eqn F.r) x • topWord a.dim := by
    have h₁ := F.included_point L t
    rw [Form.point_eq _ d le_rfl F.base, generator_point bx (iso AX) a F.base] at h₁
    exact h₁
  have hv : W.val ⟨a,le_top⟩ 0 ∈ degree T a.dim (q+1) := by
    have hd : q+1+1 = a.dim :=
      (bx x).symm.trans (Atlas.dim_eq a.admitted (a.source F.base))
    exact (congrArg (fun p => W.val ⟨a,le_top⟩ 0 ∈ degree T p (q+1)) hd).mp
      (Form.degree W a le_top 0)
  have hsub : d.base ≤ pre j.val.base a.base := le_rfl
  let τ : H a.dim → H a.dim := Display.along j.val.base d a
  let f : Substitution τ T T := Display.along_substitution h d a hsub
  have he : τ z = z :=
    Display.along_value d a j.val.base F.base
  have hd : Jacobian.hol τ z = 1 :=
    F.c.val.coords_self F.base
  have hf := Extension.extends_map (i := j) bx bx (iso AX) e h (includePole i bx)
    (q+1) ⊤ W a le_top d hsub
  rw [Form.point_eq _ d le_top F.base,Form.point_eq _ a le_top F.base]
  exact (congrArg (evaluate T z) hf).trans (send_scalar f hv (a.to_domain F.base) he hd hη)

end ReadingFrames
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.ReadingFrames.included_point
#print axioms KT3.SerreRestriction.ReadingFrames.inclusion
