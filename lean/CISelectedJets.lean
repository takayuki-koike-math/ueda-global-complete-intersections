import CIFormal
import CITransport
import CIOverlapStages

/-! # Lemma 2.4 on the products of Section 2.3 -/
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
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open JetEquations
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder base_sub)
namespace Selection
variable {T : Opens X} [T2Space Y] (S : Selection D n T)

/-- The finite solutions live in the selected products. Order m = 0 gives
the original components in the chosen line frame. -/
def Solutions (F : Coefficients S.base (Fin r)) : Prop :=
  ∀ m : ℕ, ∃ (u : Fin S.count → X → H r) (W : Fin S.count → Opens X),
    S.main.AmbientType (m+1) u ∧ (∀ j, W j ≤ S.domain j) ∧
    (∀ j p, i.val.base p ∈ W j ↔ p ∈ S.base j) ∧
    (∀ j x, x ∈ W j → AX.Good (u j) x ∧ (u j x = 0 ↔ x ∈ Set.range i.val.base) ∧
      ((S.main.chart j).toProd x).1 ∈ S.base j ∧
      truncated F m j ((S.main.chart j).toProd x).1 (u j x) = D.w (S.g j) x ∧
      (m = 0 → u j x = D.w (S.g j) x)) ∧
    ∀ d, m ≤ d → ∀ v, S.main.AmbientType (d+1) v → ∀ j p, p ∈ S.base j → ∀ a,
      IdealOrder i (i.val.base p) (m+2) (fun x => u j x a - v j x a)

theorem solutions {F : Coefficients S.base (Fin r)} (h : S.main.AmbientStages F) :
    S.Solutions F := by
  intro m
  obtain ⟨u,W,ht,_,he,hg,hc⟩ := h m
  refine ⟨u,fun j => W j ⊓ S.domain j,ht,fun _ => inf_le_right,?_,
    fun j x hx => hg j x hx.1,hc⟩
  exact fun j p => ⟨fun hp => (he j p).mp hp.1,
    fun hp => ⟨(he j p).mpr hp,(S.domain_trace j p).mpr hp⟩⟩

def Conclusion : Prop :=
  (∃! F, Formal A S.main.changes.coordinates F) ∧
    ∀ F, Formal A S.main.changes.coordinates F →
      S.Solutions F ∧ IdealStages A S.main.changes.coordinates F ∧
      (∀ d, Extends A F d) ∧
      ∃ G, Formal A S.atlas.changes.coordinates G ∧ F = JetEquations.restrict (base_sub S.small) G

variable [CompactSpace Y] [ConnectedSpace Y] [NeZero r]

theorem lemma_2_4 (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (ht : D.Transverse bx) (nt : NonTorsion i D.inv) (h : InfiniteType i D.s) :
    S.Conclusion := by
  have big := (S.atlas.ambient_infinite_iff hi).mp
    ((S.atlas.infinite_iff hi bx by' ht S.outer_cov).mp h)
  obtain ⟨uniq,stages⟩ := S.main.formal S.middle_cov nt (S.infinite_iff.mpr big)
  refine ⟨uniq,?_⟩
  intro F hf
  have hs := stages F hf
  obtain ⟨G,hG,_⟩ := (S.atlas.formal S.outer_cov nt big).1
  have eq := uniq.unique hf (S.atlas.restrict_formal S.small hG)
  refine ⟨S.solutions (S.main.ambient_stages hi hs),hs,?_,G,hG,eq⟩
  intro d
  rw [eq]
  exact ⟨S.large,JetEquations.value G d,S.small,fun a j p hp => hG.hol j p hp d a,
    fun j p hp => (restrict_value (base_sub S.small) G d j p hp).symm⟩

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.solutions
#print axioms KT3.CI.Selection.lemma_2_4
