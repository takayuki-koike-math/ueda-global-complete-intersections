import JetDivisionGerm
import JetType

/-! # Infinite type in terms of the powers of the defining ideal

IdealOrder asks for a section representing the given function germ
whose image in the analytic local ring belongs to the stated ideal
power. The equivalence below does not assume that the system at one
order is compatible with any higher-order system. -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.IdealSequence KT3.Primitive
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
    {j : J} {p : Y}

open QuotientCoherence (germAt)
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech

def IdealOrder (i : A.object ⟶ AX.object) (x : X) (d : ℕ) (g : X → ℂ) : Prop :=
  ∃ (T : Opens X) (ht : x ∈ T) (s : AX.Ring T),
    g =ᶠ[𝓝 x] Atlas.extend s ∧ germAt AX.object ht s ∈ (defining i).atPoint x ^ d

theorem order_iff_ideal {x : X} (hj : x ∈ P.W j) {g : X → ℂ} {d : ℕ} :
    Jet.Order AX x (P.w j) d g ↔ IdealOrder i x d g := by
  have h {T : Opens X} (ht : x ∈ T) (s : AX.Ring T) :
      germAt AX.object ht s ∈ (defining i).atPoint x ^ d ↔
        Jet.Order AX x (P.w j) d (Atlas.extend s) := by
    rw [eqn_span (P.frame j) hj]
    exact Jet.stalk_order_iff ht hj s (eqn (P.frame j)) d
  constructor
  · intro ho
    have hg : AX.Good g x := by
      obtain ⟨b,hb,he⟩ := ho
      have hw : AX.Good (P.w j) x := Atlas.extend_good (eqn (P.frame j)) hj
      exact (Jet.mul (Jet.pow hw d) hb).congr (EventuallyEq.symm he)
    obtain ⟨D,hs,op,hd⟩ := mem_nhds_iff.mp hg.near
    let T : Opens X := ⟨D,op⟩
    let s := AX.ofGood T g (fun _ hy => hs hy)
    have he : g =ᶠ[𝓝 x] Atlas.extend s := by
      filter_upwards [T.isOpen.eventually_mem (show x ∈ T from hd)] with y hy
      exact (Atlas.extend_eq s ⟨y,hy⟩).symm
    exact ⟨T,hd,s,he,(h hd s).mpr (ho.congr he)⟩
  · rintro ⟨T,ht,s,he,hm⟩
    exact ((h ht s).mp hm).congr he.symm

theorem big_iff_ideal (hj : p ∈ U j) {g : X → ℂ} (hg : AX.Good g (i.val.base p)) (d : ℕ) :
    g =O[𝓝 (show X from i.val.base p)] (fun x => P.w j x ^ d) ↔
      IdealOrder i (i.val.base p) d g := by
  rw [← P.order_iff_ideal ((P.trace j p).mpr hj)]
  exact ⟨fun ho => P.order_factor hj hg ho,fun h => h.big⟩

def InfiniteIdealType (N : Edges U Torus) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ u : J → X → ℂ,
    (∀ j p, p ∈ U j → AX.Good (u j) (i.val.base p) ∧ u j (i.val.base p) = 0 ∧
      fderiv ℂ (u j ∘ (P.c j).symm) (P.z j p) =
        fderiv ℂ (P.w j ∘ (P.c j).symm) (P.z j p)) ∧
    ∀ j k p, p ∈ U j → p ∈ U k →
      IdealOrder i (i.val.base p) (l+1) (fun x => transition N j k p * u k x - u j x)

theorem infinite_type_iff_ideal (N : Edges U Torus) :
    P.InfiniteType N ↔ P.InfiniteIdealType N := by
  constructor
  · intro h l hl
    obtain ⟨u,hu,hg⟩ := h l hl
    refine ⟨u,hu,?_⟩
    intro j k y hj hk
    exact (P.big_iff_ideal hj (Jet.sub (Jet.mul (Jet.constant _) (hu k y hk).1)
      (hu j y hj).1) (l+1)).mp (hg j k y hj hk)
  · intro h l hl
    obtain ⟨u,hu,hg⟩ := h l hl
    refine ⟨u,hu,?_⟩
    intro j k y hj hk
    exact (P.big_iff_ideal hj (Jet.sub (Jet.mul (Jet.constant _) (hu k y hk).1)
      (hu j y hj).1) (l+1)).mpr (hg j k y hj hk)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.order_iff_ideal
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.big_iff_ideal
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.infinite_type_iff_ideal
