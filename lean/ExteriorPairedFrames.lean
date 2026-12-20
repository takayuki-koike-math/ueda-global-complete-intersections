import ExteriorGluedCharts

/-! # Compatibility from the normalization of each frame separately

Evaluate the ideal generator in the actual bundle recovered from the ideal
sheaf. The dual pole vector on this generator must be the coordinate of the
constant scalar 1 in the test frame. No transition data are then needed.
-/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


open Descent.Frame
variable {hi gx gy S} {C : Charts gx gy Ω P t}
    {j k : C.F.C.Index} {z w : C.F.E}
    {U V W : Opens X} {x : X}

def idealValue (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) (r : Descent.Frame (sheaf i) U) (hx : x ∈ U) :
    (idealBundle hi bx by').V x :=
  (idealBundle hi bx by').data.predicate.ev
    ((idealIso hi bx by').hom.val.app (Opposite.op U) (vec r le_rfl 1)) ⟨x,hx⟩

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] in
private theorem idealValue_res (r : Descent.Frame (sheaf i) U) (h : W ≤ U) (hx : x ∈ W) :
    (idealBundle hi bx by').data.predicate.ev
      ((idealIso hi bx by').hom.val.app (Opposite.op W) (vec r h 1)) ⟨x,hx⟩ =
        idealValue hi bx by' r (h hx) := by
  let g := (idealIso hi bx by').hom
  have ht : vec r h 1 = resM h (vec r le_rfl 1) := by
    simpa only [map_one] using vec_res r le_rfl h 1
  have e : g.val.app (Opposite.op W) (resM h (vec r le_rfl 1)) =
      resM h (g.val.app (Opposite.op U) (vec r le_rfl 1)) :=
    PresheafOfModules.naturality_apply g.val (homOfLE h).op _
  rw [ht,e]
  rfl

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] in
theorem idealValue_change (r : Descent.Frame (sheaf i) U) (s : Descent.Frame (sheaf i) V)
    (hx : x ∈ U) (hy : x ∈ V) :
    idealValue hi bx by' r hx = Atlas.extend (A := AX) (W := V ⊓ U)
      (coeff s r inf_le_left inf_le_right) x • idealValue hi bx by' s hy := by
  let g := (idealIso hi bx by').hom.val.app (Opposite.op (V ⊓ U))
  let c : AX.Ring (V ⊓ U) := coeff s r inf_le_left inf_le_right
  have he : vec r (T := V ⊓ U) inf_le_right 1 =
      c • vec s inf_le_left 1 := by
    change _ = (coeff s r (T := V ⊓ U) inf_le_left inf_le_right) • vec s inf_le_left 1
    rw [← map_smul,smul_eq_mul,mul_one,coeff,vec_val]
  have hg : g (vec r inf_le_right 1) = c • g (vec s inf_le_left 1) :=
    (congrArg g he).trans (map_smul g.hom c _)
  let y : ↥(V ⊓ U) := ⟨x,hy,hx⟩
  have hz := congrArg (fun t => (idealBundle hi bx by').data.predicate.ev t y) hg
  change (idealBundle hi bx by').data.predicate.ev (g (vec r inf_le_right 1)) ⟨x,y.property⟩ =
    c.val y • (idealBundle hi bx by').data.predicate.ev (g (vec s inf_le_left 1)) ⟨x,y.property⟩ at hz
  rw [idealValue_res (hi := hi) (bx := bx) (by' := by') r inf_le_right y.property,
    idealValue_res (hi := hi) (bx := bx) (by' := by') s inf_le_left y.property,
    ← Atlas.extend_eq c y] at hz
  exact hz

namespace PolarRead
variable (K : PolarRead hi gx gy S C j z) (L : PolarRead hi gx gy S C k w)

def scalar (x : X) : ℂ := K.D.a.val.frame.read x (fun _ => 1) 0

def dual (x : X) : Module.Dual ℂ ((idealBundle hi bx by').V x) :=
  K.e.write x (Pi.single 0 1)

def Normalized : Prop := ∀ x (hx : x ∈ K.D.a.val.base),
  K.dual x (idealValue hi bx by' K.r (K.h hx)) = K.scalar x

omit [T2Space Y] in
private theorem scalar_ne (hx : x ∈ K.D.a.val.base) : K.scalar x ≠ 0 := by
  intro h
  have he : K.D.a.val.frame.read x (fun _ => 1) = 0 := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact h
  have hs := K.D.a.val.frame.write_read (K.D.a.val.valid hx) (fun _ => 1)
  rw [he,map_zero] at hs
  exact zero_ne_one (congrFun hs 0)

omit [T2Space Y] in
private theorem dual_change (hx : x ∈ K.D.a.val.base) :
    L.dual x = (K.D.poleDisplay K.e K.h).val.coefficient
      (L.D.poleDisplay L.e L.h).val 0 0 x • K.dual x := by
  have he : K.e.read x (L.dual x) =
      K.e.read x (L.dual x) 0 • (Pi.single 0 1) := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    simp
  have hs := K.e.write_read (K.h hx) (L.dual x)
  rw [he,map_smul] at hs
  exact hs.symm

omit [T2Space Y] in
theorem paired (hK : K.Normalized) (hL : L.Normalized) : K.Paired L := by
  intro x hx hy
  have he : K.scalar x = K.D.a.val.coefficient L.D.a.val 0 0 x * L.scalar x := by
    have e := K.D.a.val.coefficient_formula L.D.a.val hy (fun _ => 1) 0
    rw [Fin.sum_univ_one] at e
    exact e
  have h : L.dual x (idealValue hi bx by' K.r (K.h hx)) = K.transition L x * L.scalar x := by
    rw [idealValue_change K.r L.r (K.h hx) (L.h hy),map_smul,hL x hy]
    rfl
  rw [K.dual_change L hx,LinearMap.smul_apply,hK x hx,he,smul_eq_mul] at h
  apply mul_right_cancel₀ (L.scalar_ne hy)
  rw [← h]
  ring

end PolarRead
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.idealValue_change
#print axioms KT3.SerreRestriction.PolarRead.paired
