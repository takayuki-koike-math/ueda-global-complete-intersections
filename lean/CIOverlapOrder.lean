import CIOverlapVanishing
import JetVectorIdeal

/-! # Intrinsic interpretation of product-coordinate order along a closed embedding -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {e : Y → X} {U V : Opens Y} {n m r : ℕ} {p : Y}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open QuotientCoherence (germAt)
open KT3.Jet KT3.IdealSequence AnalyticGeometry
open KT3.SerreRestriction.StepTwo.ProductCover

namespace Patch
variable {i : A.object ⟶ AX.object}
    (P : Patch A AX (show Y → X from i.val.base) U n r)
    (hi : ClosedEmbedding.Presentation i)
    (hp : p ∈ U)


include hi hp in
theorem pull_ideal (d : ℕ) (f : X → ℂ) :
    IdealOrder i (i.val.base p) d f ↔
      ∃ h : AnalyticAt ℂ (f ∘ (P.param hp).into) ((A.chart p).e p,0),
        germ h ∈ normalIdeal ((A.chart p).e p) (Fin r) ^ d := by
  let B := P.param hp
  constructor
  · rintro ⟨W,hw,s,he,hm⟩
    have hs := B.pull _ (Atlas.extend_good s hw)
    have ht := he.comp_tendsto B.forward
    refine ⟨hs.congr ht.symm,?_⟩
    rw [(germ_eq (hg := hs)).mpr ht,← B.equiv_germ hw s]
    exact (P.mem_power hi hp d _).mp hm
  · rintro ⟨ha,hm⟩
    have hg : AX.Good f (i.val.base p) := by
      refine (B.push _ ha).congr ?_
      filter_upwards [B.right] with x hx
      exact congrArg f hx
    obtain ⟨W,hw,s,he⟩ := represent_good hg
    refine ⟨W,hw,s,he.symm,(P.mem_power hi hp d _).mpr ?_⟩
    rw [(P.param hp).equiv_germ,(germ_eq (hg := ha)).mpr (he.comp_tendsto B.forward)]
    exact hm

include hi hp in
theorem inPower_iff (d : ℕ) (f : X → H r) :
    InPower A p (f ∘ P.fromProd) d ↔
      ∀ a, IdealOrder i (i.val.base p) d (fun x => f x a) :=
  forall_congr' fun a => (P.pull_ideal hi hp d (fun x => f x a)).symm

include hi hp in
theorem push_ideal (d : ℕ) (f : Y × H r → H r) :
    InPower A p f d ↔
      ∀ a, IdealOrder i (i.val.base p) d (fun x => f (P.toProd x) a) := by
  refine Iff.trans ?_ (P.inPower_iff hi hp d (f ∘ P.toProd))
  have ht : Tendsto (fun q : H (A.chart p).dim × H r => ((A.chart p).e.symm q.1,q.2))
      (𝓝 ((A.chart p).e p,0)) (𝓝 (p,0)) :=
    (((A.chart p).e.tendsto_symm (A.mem p)).comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  apply forall_congr'
  intro a
  have he : (fun q : H (A.chart p).dim × H r =>
      f ((A.chart p).e.symm q.1,q.2) a) =ᶠ[𝓝 ((A.chart p).e p,0)]
      (fun q => ((f ∘ P.toProd) ∘ P.fromProd) ((A.chart p).e.symm q.1,q.2) a) := by
    filter_upwards [ht.eventually (P.to_from hp)] with q hq
    exact congrArg (fun z => f z a) hq.symm
  constructor
  · rintro ⟨h,hm⟩
    exact ⟨h.congr he,(germ_eq (hf := h) (hg := h.congr he)).mpr he ▸ hm⟩
  · rintro ⟨h,hm⟩
    exact ⟨h.congr he.symm,(germ_eq (hf := h) (hg := h.congr he.symm)).mpr he.symm ▸ hm⟩


end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.pull_ideal
#print axioms KT3.CI.Patch.inPower_iff
#print axioms KT3.CI.Patch.push_ideal
