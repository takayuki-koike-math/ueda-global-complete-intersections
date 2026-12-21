import CIAtlasChanges
import CIOverlapDifferential
import CIOverlapOrder

/-! # Infinite type in terms of holomorphic functions on the ambient space

The order index in AmbientType is the actual type. In IdealType the
index counts correction terms, so the shift is one.
-/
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
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}

namespace Cover
variable (P : Cover D n U)


def FixedFrame (u : J → X → H r) : Prop :=
  ∀ j p, p ∈ U j → AX.Good (u j) (i.val.base p) ∧ u j (i.val.base p) = 0 ∧
    fderiv ℂ (u j ∘ (P.chart j).c.symm) ((P.chart j).c (i.val.base p)) =
    fderiv ℂ (D.w (P.g j) ∘ (P.chart j).c.symm) ((P.chart j).c (i.val.base p))

def AmbientType (l : ℕ) (u : J → X → H r) : Prop :=
  P.FixedFrame u ∧ ∀ j k p, p ∈ U j → p ∈ U k → ∀ a,
    IdealOrder i (i.val.base p) (l+1) (fun x => transition P.N j k p * u k x a - u j x a)

def AmbientInfinite : Prop := ∀ l : ℕ, 0 < l → ∃ u, P.AmbientType l u

def toLocal (u : J → X → H r) : System J (Fin r) Y := fun j => (P.chart j).localize (u j)

def toAmbient (v : System J (Fin r) Y) : J → X → H r := fun j => (P.chart j).ambientMap (v j)

theorem normal_deriv_eq (hj : p ∈ U j) :
    fderiv ℂ (D.w (P.g j) ∘ (P.chart j).c.symm) ((P.chart j).c (i.val.base p)) =
      (P.chart j).normalMap := by
  let c := (P.chart j).c
  have hc : i.val.base p ∈ c.source := ((P.chart j).trace _ hj).1
  apply HasFDerivAt.fderiv
  apply (P.chart j).normalMap.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(c.tendsto_symm hc).eventually (P.normal j p hj),
    c.open_target.eventually_mem (c.map_source hc)] with z hz ht
  change ((P.chart j).split (c (c.symm z))).2 = D.w (P.g j) (c.symm z) at hz
  rw [c.right_inv ht] at hz
  exact hz.symm

theorem fixed_iff {u : J → X → H r} :
    P.FixedFrame u ↔ ∀ j, (P.chart j).Normalized (u j) := by
  constructor
  · intro h j p hp
    obtain ⟨ha,hz,hd⟩ := h j p hp
    rw [P.normal_deriv_eq hp] at hd
    refine ⟨ha,hz,?_⟩
    rw [← hd]
    exact ((Atlas.good_iff (P.chart j).ambient ((P.chart j).trace p hp).1).mp ha).differentiableAt.hasFDerivAt
  · intro h j p hp
    obtain ⟨ha,hz,hd⟩ := h j p hp
    exact ⟨ha,hz,hd.fderiv.trans (P.normal_deriv_eq hp).symm⟩

variable (hi : ClosedEmbedding.Presentation i)
include hi

theorem defect_iff {v : System J (Fin r) Y} (hj : p ∈ U j) (_hk : p ∈ U k) :
    InPower A p (defect P.changes.coordinates v j k p) (m+2) ↔
      ∀ a, IdealOrder i (i.val.base p) (m+2)
        (fun x => transition P.N j k p * P.toAmbient v k x a - P.toAmbient v j x a) := by
  rw [(P.chart j).push_ideal hi hj]
  apply forall_congr'
  intro a
  have he : (fun x => defect P.changes.coordinates v j k p ((P.chart j).toProd x) a)
      =ᶠ[𝓝 (show X from i.val.base p)]
        (fun x => transition P.N j k p * P.toAmbient v k x a - P.toAmbient v j x a) := by
    filter_upwards [(P.chart j).from_to hj] with x hx
    change (transition P.N j k p •
      (P.chart k).ambientMap (v k) ((P.chart j).fromProd ((P.chart j).toProd x)) -
        P.toAmbient v j x) a = _
    rw [hx]
    rfl
  exact ⟨fun ⟨W,hw,s,hs,hm⟩ => ⟨W,hw,s,he.symm.trans hs,hm⟩,
    fun ⟨W,hw,s,hs,hm⟩ => ⟨W,hw,s,he.trans hs,hm⟩⟩

theorem to_ambient_type {v : System J (Fin r) Y}
    (h : IdealType A P.changes.coordinates m v) :
    P.AmbientType (m+1) (P.toAmbient v) := by
  exact ⟨P.fixed_iff.mpr (fun j => (P.chart j).ambient_normalized (h.tangent j)),
    fun j k p hj hk => (P.defect_iff hi hj hk).mp (h.glue j k p hj hk)⟩

theorem to_local_type {u : J → X → H r} (h : P.AmbientType (m+1) u) :
    IdealType A P.changes.coordinates m (P.toLocal u) := by
  refine ⟨fun j => (P.chart j).localize_tangent (P.fixed_iff.mp h.1 j),?_⟩
  intro j k p hj hk
  apply (P.defect_iff hi hj hk).mpr
  intro a
  obtain ⟨W,hw,s,hs,hm⟩ := h.2 j k p hj hk a
  refine ⟨W,hw,s,EventuallyEq.trans ?_ hs,hm⟩
  filter_upwards [(P.chart j).from_to hj,(P.chart k).from_to hk] with x hx hx'
  change transition P.N j k p * u k ((P.chart k).fromProd ((P.chart k).toProd x)) a -
    u j ((P.chart j).fromProd ((P.chart j).toProd x)) a = _
  rw [hx,hx']

theorem ambient_type_iff (m : ℕ) :
    (∃ u, P.AmbientType (m+1) u) ↔ ∃ v, IdealType A P.changes.coordinates m v :=
  ⟨fun ⟨_,hu⟩ => ⟨_,P.to_local_type hi hu⟩,fun ⟨_,hv⟩ => ⟨_,P.to_ambient_type hi hv⟩⟩

theorem ambient_infinite_iff :
    P.AmbientInfinite ↔ IdealInfinite A P.changes.coordinates := by
  constructor
  · intro h m
    exact (P.ambient_type_iff hi m).mp (h _ (Nat.succ_pos m))
  · rintro h (_|m) hl
    · exact False.elim (lt_irrefl _ hl)
    exact (P.ambient_type_iff hi m).mpr (h m)


end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.normal_deriv_eq
#print axioms KT3.CI.Cover.fixed_iff
#print axioms KT3.CI.Cover.defect_iff
#print axioms KT3.CI.Cover.to_ambient_type
#print axioms KT3.CI.Cover.to_local_type
#print axioms KT3.CI.Cover.ambient_type_iff
#print axioms KT3.CI.Cover.ambient_infinite_iff
