import LinearProductCharts
import JetDivisionIdeal

/-! # Transfer all orders to the fixed hypersurface products -/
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
set_option maxHeartbeats 440000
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

theorem matched_infinite_type (P : ProductCover i U n) (hn : P.Normalized N)
    (g : J → Y) (hd : Function.Injective g) (hm : ∀ j, g j ∈ U j)
    (cov : iSup U = ⊤) (hi : ClosedEmbedding.Presentation i) (by' : A.Pure n)
    (hM : Modules.Invertible M) (h : IsTransverse i bx s) (hinf : InfiniteType i s)
    (e : ∀ j, Frame M (P.W j)) (he : ∀ j, LocalEqn i s (e j) (P.frame j)) :
    P.InfiniteIdealType N := by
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
  have ht (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
      transition Q.N j k p = transition N j k p := by
    rw [Q.read hj hk]
    change ratio (e (a (g j))) (e (a (g k))) (i.val.base p) = _
    rw [hg j,hg k]
    exact matched_ratio P hn he hj hk
  intro l hl
  obtain ⟨u,hu,hgl⟩ := (Q.infinite_iff hi bx by' h cov).mp hinf l hl
  refine ⟨fun j x => u j x 0,?_,?_⟩
  · intro j p hp
    obtain ⟨hf,hz,hd⟩ := hu j p hp
    have hw' : AX.Good (D.w (g j)) (i.val.base p) :=
      components_good D.s (D.frame (g j)) (Q.sub j p hp)
    obtain ⟨hf',hd'⟩ := rankOne_derivative (P.ambient j) (P.inside hp) hf hw' hd
    rw [hw j] at hd'
    exact ⟨hf',congrFun hz 0,hd'⟩
  · intro j k p hj hk
    rw [← ht j k p hj hk]
    exact hgl j k p hj hk 0

end
end KT3.CI
#print axioms KT3.CI.matched_infinite_type
