import ProductCover

/-! # Adapted coordinates and normal ratios for the primitive argument -/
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

open KT3.Primitive
variable {n : ℕ} {N : Edges O Torus}

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

def z (j : J) (p : Y) := P.c j (i.val.base p)
def change (j k : J) : H (n+1) → H (n+1) := P.c k ∘ (P.c j).symm
def factor (j k : J) : X → ℂ :=
  Atlas.extend (A := AX) (W := P.W j ⊓ P.W k)
    (Descent.Frame.coeff (P.frame j) (P.frame k) inf_le_left inf_le_right)

theorem inside {j : J} {p : Y} (hp : p ∈ O j) : i.val.base p ∈ (P.c j).source :=
  P.src j ((P.trace j p).mpr hp)

theorem on_axis {j : J} {p : Y} (hp : p ∈ O j) :
    normalCoord n (P.z j p) = 0 :=
  (P.last _ _ ((P.trace j p).mpr hp)).symm.trans
    (IdealSequence.zero p ((P.trace j p).mpr hp) (P.frame j))

theorem dense (z : H (n+1)) : (𝓝[{x | normalCoord n x ≠ 0}] z).NeBot := by
  apply (LaurentDivide.dense_near ((normalCoord n).analyticAt z) ?_).self_of_nhds
  intro he
  have h : normalCoord n = 0 := by
    have e : (⇑(normalCoord n)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := he
    have hc : HasFDerivAt (fun _ : H (n+1) => (0 : ℂ)) (0 : H (n+1) →L[ℂ] ℂ) z :=
      hasFDerivAt_const _ _
    exact ((normalCoord n).hasFDerivAt (x := z)).fderiv.symm.trans (e.fderiv_eq.trans hc.fderiv)
  let v : H (n+1) := (Slice.blocks n 1).symm (0,fun _ => 1)
  have hv : normalCoord n v = 1 := by
    change (Slice.blocks n 1 ((Slice.blocks n 1).symm (0,fun _ => 1))).2 0 = 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [h] at hv
  exact zero_ne_one hv

theorem change_at {j k : J} {p : Y} (hp : p ∈ O j) (hk : p ∈ O k) :
    AnalyticAt ℂ (P.change j k) (P.z j p) := by
  exact ((Atlas.coordinates (P.ambient j) (P.ambient k) (P.inside hp) (P.inside hk)).mp
    (AX.identity _)).2

theorem change_eq {j : J} (k : J) {p : Y} (hp : p ∈ O j) :
    P.change j k (P.z j p) = P.z k p :=
  congrArg (P.c k) ((P.c j).left_inv (P.inside hp))

theorem compare {j k : J} {p : Y} (hp : p ∈ O j) (hk : p ∈ O k) :
    ∀ᶠ z in 𝓝 (P.z j p), normalCoord n (P.change j k z) =
      normalCoord n z * P.factor j k ((P.c j).symm z) := by
  have hj' := (P.trace j p).mpr hp
  have hk' := (P.trace k p).mpr hk
  have ht := (P.c j).tendsto_symm (P.inside hp)
  filter_upwards [ht.eventually ((P.W j).isOpen.eventually_mem hj'),
    ht.eventually ((P.W k).isOpen.eventually_mem hk'),
    ht.eventually (op_eq (P.frame j) (P.frame k) hj' hk'),
    (P.c j).open_target.eventually_mem ((P.c j).map_source (P.inside hp))]
    with z hj hk he hz
  have h := P.last j _ hj
  rw [(P.c j).right_inv hz] at h
  exact (P.last k _ hk).symm.trans (he.trans ((mul_comm _ _).trans
    (congrArg (· * P.factor j k ((P.c j).symm z)) h)))

end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.inside
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.on_axis
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.dense
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.change_at
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.change_eq
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.compare
