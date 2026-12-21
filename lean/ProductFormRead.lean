import CotangentClosed
import CotangentPull

/-! # Coordinate data for the ambient and restricted holomorphic forms -/
namespace KT3.SerreRestriction.StepTwo.ProductCover
open CategoryTheory TopologicalSpace Filter Topology
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Bidegree
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : TopCat.{0}} {A : Atlas X} {n : ℕ} (b : A.Pure n)

open KT3.KahlerOne KT3.Primitive
variable {Y : TopCat.{0}} {AX : Atlas X} {AY : Atlas Y} {q : ℕ}
    {J : Type} {i : AY.object ⟶ AX.object} {O : J → Opens Y}
    (P : ProductCover i O (q+1))
    {bx : AX.Pure (q+1+1)} (by' : AY.Pure (q+1))
    [T2Space X] [CompactSpace X]

def formRead (g : Fundamental.Metric bx) (hg : g.Kahler) : P.FormRead bx by' where
  read j := Covectors.reader bx (P.c j) (P.ambient j)
  transform j k _ hj hk v := Covectors.change_chart bx (P.c j) (P.ambient j)
    (P.c k) (P.ambient k) (P.src j hj) (P.src k hk) v
  two j := Covectors.two (P.c j) (P.ambient j)
  exterior α j x hx := by
    obtain ⟨ha,he⟩ := Covectors.analytic_closed bx (P.c j) (P.ambient j) α g hg
      ((P.c j).map_source (P.src j hx))
    refine ⟨ha,fun u v => ?_⟩
    rw [KahlerOne.closed g hg α,map_zero]
    exact sub_eq_zero.mpr (he u v)
  pull j := Covectors.atSection by' (P.d j) (P.axis j)
  restrict α j p hp u := by
    rw [Covectors.pull bx (P.c j) (P.ambient j) (P.d j) (P.axis j) by' i α
      (P.sub j hp) (P.inside hp)]
    unfold readAt z
    rw [(P.c j).left_inv (P.inside hp)]
    rfl

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.formRead
