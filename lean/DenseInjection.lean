import DenseForm
import DolbeaultExt

/-! # Local criteria for injectivity of maps of Dolbeault forms -/

open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open KT3.CanonicalDual
open scoped Topology ContDiff Classical

namespace KT3.DolbeaultExt.FormMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5500

variable {X : TopCat.{0}} {A : Atlas X} {m r s : ℕ} {b : A.Pure m}
    {E : HolBundle.Object A r} {T : HolBundle.Object A s}
    (P : FormMap (𝟙 X) b b E T)

/-- In one pair of local frames, equality of the image columns at x
implies equality of the source columns at x. Only small opens are tested. -/
def InjectiveAt (d : ℕ) (x : X) : Prop :=
  ∃ (W : Opens X) (a : (dualPresentation E).Display) (c : (dualPresentation T).Display),
    x ∈ W ∧ x ∈ a.base ∧ x ∈ c.base ∧
    ∀ U : Opens X, x ∈ U → U ≤ W →
      ∀ v w : (dualPresentation E).Form U m d,
        (∀ j, (P.onOpen d U v).point c x j = (P.onOpen d U w).point c x j) →
        ∀ i, v.point a x i = w.point a x i

theorem injective_of_dense {d : ℕ} {S : Set X} (hS : Dense S)
    (hinj : ∀ x ∈ S, P.InjectiveAt d x) (U : Opens X) :
    Function.Injective (P.onOpen d U) := by
  intro v w hvw
  apply DenseForm.ext hS
  intro x hx hu
  obtain ⟨W,a,c,hw,ha,_,h⟩ := hinj x hx
  refine ⟨a,ha,?_⟩
  let V := U ⊓ W
  have hV : x ∈ V := ⟨hu,hw⟩
  have k : V ≤ U := inf_le_left
  have he : P.onOpen d V ((dualPresentation E).restrictForm m d k v) =
      P.onOpen d V ((dualPresentation E).restrictForm m d k w) := by
    rw [P.res, P.res, hvw]
  intro i
  exact (Form.point_restrict v a k ha hV i).symm.trans
    ((h V hV inf_le_right _ _ (fun j => congrArg (fun t => Form.point t c x j) he) i).trans
      (Form.point_restrict w a k ha hV i))

variable {L M : HolBundle.Object A 1} (F : FormMap (𝟙 X) b b L M)

/-- In line frames the inclusion is multiplication by a scalar. The
linear equivalence allows for a change of coordinates on the exterior algebra. -/
def ScalarAt (d : ℕ) (x : X) : Prop :=
  ∃ (W : Opens X) (a : (dualPresentation L).Display) (c : (dualPresentation M).Display),
    x ∈ W ∧ x ∈ a.base ∧ x ∈ c.base ∧
    ∃ (e : Bidegree.Alg a.dim ≃ₗ[ℂ] Bidegree.Alg c.dim) (z : ℂ), z ≠ 0 ∧
      ∀ U : Opens X, x ∈ U → U ≤ W → ∀ v : (dualPresentation L).Form U m d,
        (F.onOpen d U v).point c x 0 = z • e (v.point a x 0)

theorem ScalarAt.injective {d : ℕ} {x : X} (h : F.ScalarAt d x) :
    F.InjectiveAt d x := by
  obtain ⟨W,a,c,hw,ha,hc,e,z,hz,h⟩ := h
  refine ⟨W,a,c,hw,ha,hc,?_⟩
  intro U hu hk v w he i
  have h0 := he 0
  rw [h U hu hk v,h U hu hk w] at h0
  rw [Subsingleton.elim i 0]
  exact e.injective (smul_right_injective _ hz h0)

end KT3.DolbeaultExt.FormMap

#print axioms KT3.DolbeaultExt.FormMap.injective_of_dense
#print axioms KT3.DolbeaultExt.FormMap.ScalarAt.injective
