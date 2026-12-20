import DolbeaultExt
import ANNS.ChapterIII.DolbeaultChartRestriction
import ANNS.ChapterIII.CanonicalBlade

/-! # Top-degree holomorphic sections in an arbitrary display

The generator is defined on the entire base of the display, including
when the base is empty. Its column is the constant ordered coordinate
monomial, with the tensor factors in the ANNS convention.
-/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.DolbeaultExt
noncomputable section

variable {X : TopCat.{0}} {A : Atlas X} {m r : ℕ}
    {M : Serre.Coefficients A} {E : HolBundle.Object A r}
    (b : A.Pure m) (e : M ≅ E.sheaf) {U V : Opens X}

/-- Twisted sections identify with the full Dolbeault kernel, on each open. -/
def twistKernel (U : Opens X) :
    sec (Serre.twist b M) U ≃+ (dualPresentation E).Kernel U m :=
  (RankDescent.localIso (Serre.twistSheaf b e) U).toAddEquiv.trans
    (Tangent.omegaSections b m (Dual.bundle E.data) U)

theorem encodeTwist_res (h : V ≤ U) (s : sec (Serre.twist b M) U) :
    encodeTwist b e V (resM h s) =
      (dualPresentation E).restrictForm m 0 h (encodeTwist b e U s) := by
  let j := (Serre.twistSheaf b e).hom
  have hj : j.val.app (op V) (resM h s) = resM h (j.val.app (op U) s) :=
    PresheafOfModules.naturality_apply j.val (homOfLE h).op s
  let g := Tangent.omegaSections b m (Dual.bundle E.data)
  exact (congrArg (fun v => (g V v).val) hj).trans
    (Tangent.omegaSections_restrict b m (Dual.bundle E.data) h (j.val.app (op U) s))

theorem encodeTwist_smul (f : A.functions.ring U) (s : sec (Serre.twist b M) U)
    (a : (dualPresentation E).Display) {x : X} (ha : x ∈ a.base) (hu : x ∈ U) (j : Fin r) :
    Form.point (encodeTwist b e U (f • s)) a x j =
      f.val ⟨x,hu⟩ • Form.point (encodeTwist b e U s) a x j := by
  let C := Tangent.omegaEncoding b m (Dual.bundle E.data)
  let P := (Tangent.valued b m (Dual.bundle E.data)).data
  let l := (Serre.twistSheaf b e).hom.val.app (op U)
  have hl : l (f • s) = f • l s := map_smul l.hom f s
  change Form.point (C.toForm U (P.fromSheaf U (l (f • s)))) a x j =
    _ • Form.point (C.toForm U (P.fromSheaf U (l s))) a x j
  rw [hl,C.toForm_apply _ a ha hu,C.toForm_apply _ a ha hu]
  exact congrFun (map_smul (C.read a x) (f.val ⟨x,hu⟩) (P.predicate.ev (l s) ⟨x,hu⟩)) j

abbrev topWord (n : ℕ) := monomial (fullIndex n) (emptyIndex n)

theorem topWord_eq (n : ℕ) : topWord n = dzStar n := by
  rw [topWord,monomial_basis]
  exact canonical_blade _ _

include b in
private theorem topCol (a : (dualPresentation E).Display) :
    ∃ z : (dualPresentation E).Kernel a.base m,
      ∀ j, z.val.val ⟨a,le_rfl⟩ j = (1 : Scalar a.domain) ⊗ₜ[ℂ] topWord a.dim := by
  let v : Column a.domain r := fun _ => (1 : Scalar a.domain) ⊗ₜ[ℂ] topWord a.dim
  have hv (j : Fin r) (x : H a.dim) (hx : x ∈ a.domain) :
      Bidegree.evaluate a.domain x (v j) = topWord a.dim := by
    dsimp only [v]
    rw [evaluate_basic,show (1 : Scalar a.domain).val x = 1 from one_value hx,one_smul]
  have ht : TypedColumn m 0 v := by
    intro j
    apply type_of_evaluate
    intro z hz
    have he : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source (a.from_domain hz)))
    rw [hv j _ hz,topWord_eq,he]
    exact canonical_type _
  have hc : WithFrame.component a.domain r .anti v = 0 := by
    funext j
    apply (zero_iff_analytic (ht j)).mpr
    intro l z hz
    exact (analyticAt_const (v := l (topWord a.dim))).congr
      ((a.domain.isOpen.eventually_mem hz).mono fun _ hy => congrArg l (hv j _ hy).symm)
  have hclosed : (dualPresentation E).dbar a.base m 0 (a.assemble v ht) = 0 := by
    apply a.form_ext
    change WithFrame.component a.domain r .anti ((a.assemble v ht).val ⟨a,le_rfl⟩) = 0
    rw [a.assemble_column,hc]
  exact ⟨⟨a.assemble v ht,hclosed⟩,fun j => congrFun (a.assemble_column v ht) j⟩

theorem exists_generator (a : (dualPresentation E).Display) :
    ∃ s : sec (Serre.twist b M) a.base, ∀ j,
      (encodeTwist b e a.base s).val ⟨a,le_rfl⟩ j =
        (1 : Scalar a.domain) ⊗ₜ[ℂ] monomial (fullIndex a.dim) (emptyIndex a.dim) := by
  obtain ⟨v,hv⟩ := topCol b a
  obtain ⟨s,rfl⟩ := (twistKernel b e a.base).surjective v
  exact ⟨s,hv⟩

def generator (a : (dualPresentation E).Display) : sec (Serre.twist b M) a.base :=
  (exists_generator b e a).choose

theorem generator_column (a : (dualPresentation E).Display) (j : Fin r) :
    (encodeTwist b e a.base (generator b e a)).val ⟨a,le_rfl⟩ j =
      (1 : Scalar a.domain) ⊗ₜ[ℂ] monomial (fullIndex a.dim) (emptyIndex a.dim) :=
  (exists_generator b e a).choose_spec j

theorem generator_point (a : (dualPresentation E).Display) {x : X} (hx : x ∈ a.base) (j : Fin r) :
    Form.point (encodeTwist b e a.base (generator b e a)) a x j = topWord a.dim := by
  rw [Form.point_eq _ a le_rfl hx, Display.atPoint, generator_column b e a j, evaluate_basic,
    show (1 : Scalar a.domain).val (a.e x) = 1 from one_value (a.to_domain hx), one_smul]

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.twistKernel
#print axioms KT3.DolbeaultExt.encodeTwist_res
#print axioms KT3.DolbeaultExt.encodeTwist_smul
#print axioms KT3.DolbeaultExt.exists_generator
#print axioms KT3.DolbeaultExt.generator_point