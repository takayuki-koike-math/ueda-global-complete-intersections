import ProductPoleFrame

/-! # Intrinsic local sections and their meromorphic representatives -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open KT3.FlatExtension
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n) (cov : iSup U = ⊤)
    (L : HolBundle.Object A 1)

open AnalyticGeometry.Cartier.Pullback Descent Descent.Frame

variable {P cov L}
namespace UnitLift
variable (D : P.UnitLift cov L)

def tau (j k : J) (x : X) : ℂ :=
  if h : x ∈ P.W j ⊓ P.W k then
    (FlatPicard.atlas AX P.W).object.value (U := patches P.W j ⊓ patches P.W k)
      ⟨⟨x,Opens.mem_iSup.mpr ⟨j,h.1⟩⟩,h⟩
      (coeff (D.basis.frame j) (D.basis.frame k) inf_le_left inf_le_right)
  else 0

theorem tau_eq (j k : J) (x : X) (hx : x ∈ P.W j ⊓ P.W k) :
    D.tau j k x = Cech.transition (inflate P.W D.basis.edge) j k x := by
  let p : Domain P.W := ⟨x,Opens.mem_iSup.mpr ⟨j,hx.1⟩⟩
  rw [tau,dite_eq_left hx]
  refine (D.basis.transition j k ⟨p,hx⟩).trans ?_
  exact congrArg UedaEstimate.point (eval_inflate P.W D.basis.edge j k p hx.1 hx.2).symm

def meromorphic (ν : ℕ) (s : D.Sections ν) :=
  quotient (P := P) ν (fun j => D.numerator ν j (s j))

def Matches (ν : ℕ) (s : D.Sections ν) : Prop :=
  ∀ j k p, p ∈ U j → p ∈ U k →
    (fun x => D.tau j k x * D.meromorphic ν s k x - D.meromorphic ν s j x) =O[
      𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j

def framed (hn : ¬ Isomorphic L (Line.trivial A)) (ν : ℕ) (hν : 0 < ν)
    (s : D.Sections ν) (h : D.Matches ν s) : P.Framed cov where
  edge := inflate P.W D.basis.edge
  closed := closed_inflate P.W _ D.basis.closed
  nontrivial := FlatPicard.trace_nonzero (Atlas.regular_of_morphism i) P.trace cov
    D.lift D.basis hn
  ν := ν
  pos := hν
  numerator j := D.numerator ν j (s j)
  overlap j k p hj hk := by
    refine (h j k p hj hk).congr' ?_ EventuallyEq.rfl
    have hm : i.val.base p ∈ P.W j ⊓ P.W k := ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩
    filter_upwards [((P.W j ⊓ P.W k).isOpen.eventually_mem hm).filter_mono
      nhdsWithin_le_nhds] with x hx
    rw [D.tau_eq j k x hx]
    rfl

end UnitLift

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.tau_eq
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.framed
