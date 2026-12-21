import FixedLaurent
import ProductPoleOverlap

/-! # Finite Laurent polynomials as sections of the pole sheaf on each patch -/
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
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1450000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

attribute [local instance] OrderedCech.has_ext
open AnalyticGeometry.Potentials.FlatLines HolBundle
variable {cov : iSup O = ⊤} {L : HolBundle.Object A 1}

variable {m : ℕ} (a : ℕ → J → Y → ℂ) (ha : ∀ l ≤ m, Hol A O (a l))

def fixedRing (ha : ∀ l ≤ m, Hol A O (a l)) (j : J) : AX.Ring (P.W j) :=
  ⟨fun x => P.fixedNumerator m a j x.val,
    (Atlas.mem_iff AX (P.W j) _).mpr ⟨P.fixedNumerator m a j,P.fixed_hol a ha j,fun _ => rfl⟩⟩

namespace UnitLift
variable {P}
variable (D : P.UnitLift cov L)

def fixedSection (ha : ∀ l ≤ m, Hol A O (a l)) : D.Sections m :=
  fun j => (D.numerator m j).symm (P.fixedRing a ha j)

theorem fixed_numerator (j : J) (x : X) (hx : x ∈ P.W j) :
    D.hol m (D.fixedSection a ha) j x = P.fixedNumerator m a j x := by
  rw [hol,fixedSection,Equiv.apply_symm_apply]
  exact Atlas.extend_eq (A := AX) (W := P.W j) (P.fixedRing a ha j) ⟨x,hx⟩

theorem fixed_meromorphic (j : J) (x : X) (hx : x ∈ P.W j) (hw : P.w j x ≠ 0) :
    D.meromorphic m (D.fixedSection a ha) j x =
      value m a j (P.projectBase j x) (P.w j x) := by
  change D.hol m (D.fixedSection a ha) j x / P.w j x ^ m = _
  rw [D.fixed_numerator a ha j x hx,P.fixed_pole a j x hw]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hw)

theorem fixed_matches (e : Edges O Torus)
    (ht : ∀ j k p, p ∈ O j → p ∈ O k → ∀ᶠ x in 𝓝 (show X from i.val.base p),
      D.tau j k x = transition e j k p)
    (ho : ∀ j k p, p ∈ O j → p ∈ O k →
      (fun x => transition e j k p * value m a k (P.projectBase k x) (P.w k x) -
        value m a j (P.projectBase j x) (P.w j x))
        =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j) :
    D.Matches m (D.fixedSection a ha) := by
  intro j k p hj hk
  refine (ho j k p hj hk).congr' ?_ EventuallyEq.rfl
  have hm : i.val.base p ∈ P.W j ⊓ P.W k := ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩
  filter_upwards [((P.W j ⊓ P.W k).isOpen.eventually_mem hm).filter_mono nhdsWithin_le_nhds,
    (ht j k p hj hk).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx he hn
  have hw : P.w k x ≠ 0 := right_ne_zero_of_mul (a := P.factor k j x) (by
    rw [← P.w_change k j x ⟨hx.2,hx.1⟩]; exact hn)
  rw [he,D.fixed_meromorphic a ha j x hx.1 hn,D.fixed_meromorphic a ha k x hx.2 hw]

theorem fixed_read (hn : ¬ Isomorphic L (Line.trivial A)) (hm : 0 < m)
    (ho : D.Matches m (D.fixedSection a ha)) {l : ℕ} (hl : l ≤ m)
    {j : J} {p : Y} (hp : p ∈ O j) :
    (D.framed hn m hm (D.fixedSection a ha) ho).datum.coeff l j p = a l j p := by
  let F := (D.framed hn m hm (D.fixedSection a ha) ho).datum
  have hx := (P.trace j p).mpr hp
  have hf := chartNumerator_hol (P.c j) _ (P.ambient j) (P.inside hp)
    (F.hol j _ hx)
  rw [P.scalar_axis hp] at hf
  refine LaurentDivide.recover_cleared (a := fun i => a i j p) hf ?_ hl
  filter_upwards [(P.ray_read hp).filter_mono nhdsWithin_le_nhds,
    ((P.ray_tendsto hp).eventually ((P.W j).isOpen.eventually_mem hx)).filter_mono
      nhdsWithin_le_nhds] with w hw hx'
  change D.hol m (D.fixedSection a ha) j (P.ray j p w) = _
  rw [D.fixed_numerator a ha j _ hx',fixedNumerator,hw.1,hw.2]
  rfl

end UnitLift

end KT3.SerreRestriction.StepTwo.ProductCover
end
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.fixedSection
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.fixed_numerator
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.fixed_meromorphic
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.fixed_matches
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.fixed_read
