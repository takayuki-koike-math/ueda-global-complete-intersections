import JetShrinkCover

/-! # Restrictions of the unitary transitions preserve the non-torsion condition -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.IdealSequence KT3.Primitive KT3.ResidueStalks
attribute [local instance] OrderedCech.has_ext
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {V : J → Opens Y} (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))
    {j k : J} {p : Y} {N : Edges U Torus}
open ANNS.ChapterII.OrderedCech.TopologicalComparison

def innerRefinement (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y)) :
    OrderedCech.Refinement U V := ⟨id,base_sub small⟩

def shrinkEdges (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))
    (N : Edges U Torus) : Edges V Torus :=
  OrderedCech.pull (GX Y Torus).obj (innerRefinement small) 1 N

theorem shrink_transition (N : Edges U Torus) (hj : p ∈ V j) (hk : p ∈ V k) :
    transition (shrinkEdges small N) j k p = transition N j k p :=
  congrArg point (Cech.refine_value (innerRefinement small) N j k p hj hk)

theorem shrink_closed (cl : Cech.Closed N) : Cech.Closed (shrinkEdges small N) :=
  Cech.refine_closed (innerRefinement small) cl

theorem shrink_normalized (hn : P.Normalized N) :
    (P.shrinkBase small).Normalized (shrinkEdges small N) := by
  intro j k y hj hk
  let Q := P.shrinkBase small
  have hx : i.val.base y ∈ Q.W j ⊓ Q.W k := ⟨(Q.trace j y).mpr hj,(Q.trace k y).mpr hk⟩
  rw [P.shrink_factor small hx,shrink_transition small N hj hk]
  exact hn j k y (base_sub small j hj) (base_sub small k hk)

theorem shrink_class (cov : iSup U = ⊤) (cov' : iSup V = ⊤) (cl : Cech.Closed N) :
    Cech.classOf cov' (shrinkEdges small N) (shrink_closed small cl) = Cech.classOf cov N cl :=
  Cech.refine_class (innerRefinement small) cov cov' N cl

theorem shrink_nontorsion (cov : iSup U = ⊤) (cov' : iSup V = ⊤) (cl : Cech.Closed N) :
    NoTorsion cov' (shrinkEdges small N) (shrink_closed small cl) ↔ NoTorsion cov N cl := by
  have e (d : ℕ) :
      Cech.classOf cov' (negative (shrinkEdges small N) d)
          (negative_closed (shrink_closed small cl) d) =
        Cech.classOf cov (negative N d) (negative_closed cl d) := by
    rw [negative_class cov' (shrink_closed small cl) d,negative_class cov cl d,
      shrink_class small cov cov' cl]
  exact ⟨fun h d hd => (e d).symm.trans_ne (h d hd),fun h d hd => (e d).trans_ne (h d hd)⟩

theorem shrink_infinite (h : P.InfiniteType N) :
    (P.shrinkBase small).InfiniteType (shrinkEdges small N) := by
  intro m hm
  obtain ⟨u,hu,ho⟩ := h m hm
  let Q := P.shrinkBase small
  refine ⟨u,?_,?_⟩
  · intro j p hp
    obtain ⟨ha,hz,hd⟩ := hu j p (base_sub small j hp)
    refine ⟨ha,hz,hd.trans ?_⟩
    have e := P.shrink_w small ((Q.trace j p).mpr hp)
    exact (e.comp_tendsto ((P.c j).tendsto_symm (P.inside (base_sub small j hp)))).fderiv_eq.symm
  · intro j k p hj hk
    rw [shrink_transition small N hj hk]
    refine (ho j k p (base_sub small j hj) (base_sub small k hk)).congr' EventuallyEq.rfl ?_
    exact (P.shrink_w small ((Q.trace j p).mpr hj)).symm.mono fun x hx => congrArg (· ^ (m+1)) hx

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_transition
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_closed
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_normalized
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_class
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_nontorsion
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_infinite
