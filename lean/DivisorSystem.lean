import LaurentGerm
import LaurentDivideFamily

/-! # Ambient defining equations and the order-one overlap condition -/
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
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}

    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

open AnalyticGeometry.Adjunction
open Descent.Frame
variable {V W : Opens X} {x : X}

open Asymptotics

/-- Local base maps and local trivializations of the divisor ideal. -/
structure DivisorSystem (i : A.object ⟶ AX.object) (O : J → Opens Y) where
  W : J → Opens X
  frame : ∀ j, Descent.Frame (sheaf i) (W j)
  base : J → X → Y
  hol : ∀ j x, x ∈ W j → AX.RegularAt A (base j) x
  maps : ∀ j x, x ∈ W j → base j x ∈ O j
  cover : range (i.val.base : Y → X) ⊆ ⋃ j, (W j : Set X)
  trace : ∀ j p, i.val.base p ∈ W j → p ∈ O j

namespace DivisorSystem
variable (D : DivisorSystem i O)

def w (j : J) := Atlas.extend (eqn (D.frame j))

def term (F : LaurentFamily A O Q) (u : Q) (j : J) (x : X) :=
  value (F.cap u) (F.coeff u) j (D.base j x) (D.w j x)

/-- O(w_j) on the punctured neighborhood of each point of the overlap.
No estimate is required uniformly in the twist or the pole order. -/
def OrderOne (F : LaurentFamily A O Q) : Prop :=
  ∀ (u : Q) (j k : J) (p : Y), i.val.base p ∈ D.W j → i.val.base p ∈ D.W k →
    (fun x => transition (F.edge u) j k p * D.term F u k x - D.term F u j x)
      =O[𝓝[{x | D.w j x ≠ 0}] (show X from i.val.base p)] D.w j

variable (bx : AX.Pure (q+1+1)) (r : X)

def baseAt (j : J) := D.base j ∘ (bx.coord r).symm

def wAt (j : J) := D.w j ∘ (bx.coord r).symm

def ratioAt (k j : J) : H (q+1+1) → ℂ :=
  Atlas.extend (A := AX) (W := D.W k ⊓ D.W j)
    (Descent.Frame.coeff (D.frame k) (D.frame j) inf_le_left inf_le_right) ∘ (bx.coord r).symm

theorem holBase (by' : A.Pure (q+1)) {j : J}
    (hx : x ∈ (bx.coord r).source) (hj : x ∈ D.W j) :
    HolBase A (D.baseAt bx r j) (bx.coord r x) := by
  let y := D.base j x
  have h := D.hol j x hj
  have hy : D.baseAt bx r j (bx.coord r x) = y :=
    congrArg (D.base j) ((bx.coord r).left_inv hx)
  refine ⟨_, by'.admitted y, hy.symm ▸ by'.mem y, ?_,
    ((Atlas.coordinates (bx.admitted r) (by'.admitted y) hx (by'.mem y)).mp h).2⟩
  exact ((bx.coord r).tendsto_symm hx).eventually
    (h.1.eventually ((by'.coord y).open_source.eventually_mem (by'.mem y)))

theorem holW {j : J} (hx : x ∈ (bx.coord r).source) (hj : x ∈ D.W j) :
    AnalyticAt ℂ (D.wAt bx r j) (bx.coord r x) :=
  (Atlas.good_iff (bx.admitted r) hx).mp (Atlas.extend_good (eqn (D.frame j)) hj)

theorem holRatio {j k : J} (hx : x ∈ (bx.coord r).source)
    (hk : x ∈ D.W k) (hj : x ∈ D.W j) :
    AnalyticAt ℂ (D.ratioAt bx r k j) (bx.coord r x) :=
  (Atlas.good_iff (bx.admitted r) hx).mp
    (Atlas.extend_good (A := AX) (W := D.W k ⊓ D.W j)
      (Descent.Frame.coeff (D.frame k) (D.frame j) inf_le_left inf_le_right) ⟨hk,hj⟩)

theorem readW (j : J) (hx : x ∈ (bx.coord r).source) :
    D.wAt bx r j (bx.coord r x) = D.w j x :=
  congrArg (D.w j) ((bx.coord r).left_inv hx)

theorem ratio_eq {j k : J} (hx : x ∈ (bx.coord r).source)
    (hk : x ∈ D.W k) (hj : x ∈ D.W j) :
    D.wAt bx r j (bx.coord r x) =
      D.ratioAt bx r k j (bx.coord r x) * D.wAt bx r k (bx.coord r x) := by
  rw [D.readW bx r j hx,D.readW bx r k hx,ratioAt,Function.comp_apply,(bx.coord r).left_inv hx]
  exact (op_eq (D.frame k) (D.frame j) hk hj).self_of_nhds

end DivisorSystem
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.holBase
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.holW
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.holRatio
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.readW
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.ratio_eq
