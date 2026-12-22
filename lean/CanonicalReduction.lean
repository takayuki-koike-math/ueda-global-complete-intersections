import Corollary12
import Proposition31Complete

/-! # Proposition 3.1 with the canonical divisor section of Corollary 1.2

On products with matched ideal generators, the two presentations have
the same component functions and the same transition coefficients.
The order of gluing therefore does not change. -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y}

open Descent Descent.Frame KT3.IdealSequence KT3.SerreRestriction.StepTwo
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin 1 → Frame.sec M ⊤} {N : Edges U Torus} {bx : AX.Pure (n+1)}

variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

/-- Use the same order-m solutions in the two matched frames. -/
private theorem matched_canonical (P : ProductCover i U n) (hn : P.Normalized N)
    (g : J → Y) (hd : Function.Injective g) (hm : ∀ j, g j ∈ U j)
    (cov : iSup U = ⊤) (hi : ClosedEmbedding.Presentation i) (by' : A.Pure n)
    (hM : Modules.Invertible M) (h : IsTransverse i bx s) (hz : NoOtherZeros i s)
    (hinf : InfiniteType i s)
    {L : Modules.Mod AX.object.space.toRingedSpace} {t : Fin 1 → Frame.sec L ⊤}
    (f : ∀ j, Frame L (P.W j)) (hf : ∀ j, LocalEqn i t (f j) (P.frame j)) :
    InfiniteType i t := by
  choose e he using fun j => matched_frame hM h hz (P.frame j)
  obtain ⟨a,ha,hg⟩ := product_indices g hd hm cov
  let D : LineAtlas i 1 :=
    { M := M
      inv := hM
      s := s
      G := fun p => P.W (a p)
      frame := fun p => e (a p)
      center := fun p => (P.trace (a p) p).mpr (ha p)
      unit := by
        intro y z p hy hz
        change ‖ratio (e (a y)) (e (a z)) (i.val.base p)‖ = 1
        rw [matched_ratio P hn he ((P.trace (a y) p).mp hy) ((P.trace (a z) p).mp hz)]
        exact point_norm _ }
  have hw (j : J) : (fun x => D.w (g j) x 0) = P.w j := by
    change (fun x => components s (e (a (g j))) x 0) = P.w j
    rw [hg j]
    unfold components ProductCover.w
    rw [show eqn (P.frame j) = _ from he j]
  let Q : Cover D n U :=
    { g := g
      sub := by
        intro j p hp
        change i.val.base p ∈ P.W (a (g j))
        rw [hg j]
        exact (P.trace j p).mpr hp
      chart := productPatch P
      normal := by
        intro j p hp
        filter_upwards [(P.W j).isOpen.eventually_mem ((P.trace j p).mpr hp)] with x hx
        funext l
        rw [Subsingleton.elim l 0]
        exact (P.last j x hx).symm.trans (congrFun (hw j) x).symm }
  let B : Frames i L U :=
    { W := P.W
      frame := f
      sub := fun j y hy => (P.trace j y).mpr hy
      unit := by
        intro j k y hj hk
        rw [matched_ratio P hn hf ((P.trace j y).mp hj) ((P.trace k y).mp hk)]
        exact point_norm _ }
  intro m hm'
  obtain ⟨u,hu⟩ := (Q.infinite_iff hi bx by' h cov).mp hinf m hm'
  obtain ⟨hu,hgl⟩ := (Q.ofType_iff m u).mpr hu
  refine ⟨J,U,cov,B,u,?_,?_⟩
  · intro j y hy
    have hc : components t (f j) = components s (e (a (g j))) := by
      rw [hg j]
      funext x l
      rw [Subsingleton.elim l 0]
      unfold components
      rw [← show eqn (P.frame j) = _ from hf j, ← show eqn (P.frame j) = _ from he j]
    change SameFirst AX (u j) (components t (f j)) _
    rw [hc]
    exact hu j y hy
  · intro j k y hj hk l
    have hratio : ratio (B.frame j) (B.frame k) (i.val.base y) =
        ratio (Q.frames.frame j) (Q.frames.frame k) (i.val.base y) := by
      change ratio (f j) (f k) _ = ratio (e (a (g j))) (e (a (g k))) _
      rw [hg j,hg k,matched_ratio P hn he hj hk,matched_ratio P hn hf hj hk]
    rw [hratio]
    exact hgl j k y hj hk l

open AnalyticGeometry KT3.LaurentFamily

/-- The precise premise in the paper, using the canonical section of [Y]. -/
def CanonicalHypersurfaceAssertion : Prop :=
  ∀ {Z Y : TopCat.{0}} [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    [ConnectedSpace Z] [ConnectedSpace Y] {B : Atlas Z} {A : Atlas Y}
    {a : A.object ⟶ B.object} {q : ℕ} (ha : ClosedEmbedding.Presentation a)
    (bs : B.Pure (q+1+1)) (by' : A.Pure (q+1)) (g : Fundamental.Metric bs),
    g.Kahler →
    SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal ha bs by').sheaf 1 →
    HypersurfaceInfiniteType ha bs by' →
    ∃ V : Opens Z, (∀ p, a.val.base p ∈ V) ∧ FlatOn (Hypersurface.divisorLine ha bs by').sheaf V

/-- Transfer the premise without using the proof of Corollary 1.2. -/
theorem hypersurface_of_canonical (hyp : CanonicalHypersurfaceAssertion) :
    HypersurfaceAssertion := by
  intro Z Y _ _ _ _ _ B A a q ha bs by' g hk flat L t hL tr hz h
  have closed : Topology.IsClosedEmbedding (show Y → Z from a.val.base) := ha.closed
  let : T2Space Y := closed.toIsEmbedding.t2Space
  let : CompactSpace Y := closed.compactSpace
  obtain ⟨D,⟨_,_,_,hn,_⟩,_⟩ := KT3.LocalChoice.coordinates_2_3 ha by' g flat
  have hcan : HypersurfaceInfiniteType ha bs by' :=
    matched_canonical D.product hn D.g D.distinct D.contains D.cover ha by' hL tr hz h
      (fun j => Hypersurface.divisorFrame ha bs by' (D.product.frame j))
      (t := Hypersurface.equations ha bs by')
      (fun j => (Hypersurface.canonical_local ha bs by' (D.product.frame j)).symm)
  obtain ⟨V,hV,hf⟩ := hyp ha bs by' g hk flat hcan
  exact FlatOn.flatNear (Hypersurface.divisorLine ha bs by').rank hf hV

end
end KT3.CI

namespace KT3.CI
noncomputable section
open Descent Descent.Frame AnalyticGeometry

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r : ℕ} {T : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ConnectedSpace Y] {q : ℕ} {s : Fin (r+1) → Frame.sec M ⊤}
    {bx : AX.Pure (q+1+(r+1))}

/-- Proposition 3.1, assuming just the canonical-section formulation. -/
theorem proposition_3_1_of_corollary
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (hz : NoOtherZeros i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) (ht : ∀ p, i.val.base p ∈ T)
    (hyp : CanonicalHypersurfaceAssertion) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V :=
  proposition_3_1_complete by' tr hi hM flat hinf hz gx hk ht (hypersurface_of_canonical hyp)

end
end KT3.CI

#print axioms KT3.CI.hypersurface_of_canonical
#print axioms KT3.CI.proposition_3_1_of_corollary
