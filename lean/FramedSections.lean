import FlatTrace
import ProductSupremum
import ProductNumerator

/-! # Meromorphic coefficients in parallel unit frames on the ambient open family

The cocycle lives on the neighborhood of the divisor and need not extend
to the ambient manifold. A meromorphic coefficient in the chosen frame is a
section of the structure sheaf divided by the indicated defining power. -/
open CategoryTheory Filter TopologicalSpace Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open scoped Topology Classical
open KT3.IdealSequence KT3.Leading
noncomputable section
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} {P : ProductCover i O n}


attribute [local instance] OrderedCech.has_ext
variable {cov : iSup O = ⊤}

def quotient (ν : ℕ) (v : ∀ j, AX.Ring (P.W j)) (j : J) (x : X) :=
  Atlas.extend (A := AX) (W := P.W j) (v j) x / P.w j x ^ ν

structure Framed (P : ProductCover i O n) (cov : iSup O = ⊤) where
  edge : Edges P.W Torus
  closed : Cech.Closed edge
  nontrivial : Cech.classOf cov (FlatTrace.restrict i.val.base P.trace edge)
    (FlatTrace.closed i.val.base P.trace edge closed) ≠ 0
  ν : ℕ
  pos : 0 < ν
  numerator : ∀ j, AX.Ring (P.W j)
  overlap : ∀ j k p, p ∈ O j → p ∈ O k →
    (fun x => transition edge j k x * quotient (P := P) ν numerator k x -
      quotient (P := P) ν numerator j x) =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j

namespace Framed
variable (D : P.Framed cov)

def datum : P.Datum cov where
  edge := FlatTrace.restrict i.val.base P.trace D.edge
  closed := FlatTrace.closed i.val.base P.trace D.edge D.closed
  nontrivial := D.nontrivial
  ν := D.ν
  pos := D.pos
  s := quotient (P := P) D.ν D.numerator
  v j := Atlas.extend (A := AX) (W := P.W j) (D.numerator j)
  hol j _ hx := Atlas.extend_good (A := AX) (W := P.W j) _ hx
  pole j x _ hn := by
    change _ = P.w j x ^ D.ν * (_ / P.w j x ^ D.ν)
    exact (mul_div_cancel₀ _ (pow_ne_zero _ hn)).symm
  overlap j k p hj hk := by
    refine (D.overlap j k p hj hk).congr' ?_ EventuallyEq.rfl
    filter_upwards [(FlatTrace.germ i.val.base P.trace D.edge j k p hj hk).filter_mono
      nhdsWithin_le_nhds] with x hx
    rw [hx]

theorem holomorphic (l : ℕ) : Hol A O (D.datum.coeff l) :=
  P.holCoef D.ν D.datum.v D.datum.hol l

theorem expansion {p : Y} {j : J} (hj : p ∈ O j) :
    ∃ R : X → ℂ, ContinuousAt R (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
        quotient (P := P) D.ν D.numerator j x - P.sectionTerm D.ν D.datum.v j x =
          P.w j x * R x :=
  P.sectionTail D.ν D.datum.v D.datum.s D.datum.hol D.datum.pole hj

end Framed
end KT3.SerreRestriction.StepTwo.ProductCover
end
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Framed.datum
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Framed.holomorphic
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Framed.expansion
