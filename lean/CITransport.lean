import CIFrames
import CIRefine
import CIMixedTransfer

/-! # Transporting type from uncoordinatized ambient data -/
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


open Descent Descent.Frame
variable {m : ℕ}

theorem realize_type [T2Space Y] (D : LineAtlas i r)
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (h : D.Transverse bx) (w : HasType i D.s m) :
    ∃ (E : D.Reframe) (V : Y → Opens Y) (P : Cover E.atlas n V),
      iSup V = ⊤ ∧ ∃ u, P.AmbientType m u := by
  obtain ⟨K,V,cov,B,u,hu⟩ := w
  have all (y : Y) : ∃ k, y ∈ V k :=
    Opens.mem_iSup.mp (show y ∈ iSup V by rw [cov]; trivial)
  choose a ha using all
  let E : D.Reframe :=
    { G := fun y => B.W (a y)
      frame := fun y => B.frame (a y)
      center := fun y => B.sub _ _ (ha y)
      unit := fun y z p => B.unit (a y) (a z) p }
  have ht : E.atlas.Transverse bx := h
  have exist (p : Y) : Nonempty (Product i n r p (E.G p) (E.atlas.w p)) :=
    product_at hi bx by' p (E.center p) (E.atlas.good (E.atlas.center p))
      (E.atlas.zeros ht p) (E.atlas.surj ht p)
  let C := fun p => Classical.choice (exist p)
  let L (p : Y) := (C p).outer
  let R : Cover E.atlas n L :=
    { g := id
      chart := fun p => (C p).patch
      sub := fun y _ h => (C y).inside h
      normal := fun y _ h => (C y).normal h }
  let W (p : Y) := L p ⊓ V (a p)
  let P := R.refine id (show ∀ p, W p ≤ L (id p) from fun _ => inf_le_left)
  refine ⟨E,W,P,top_unique ?_,fun y => u (a y),?_⟩
  · intro y _
    have hm := (C y).closed_inner (subset_closure (C y).center_inner)
    exact Opens.mem_iSup.mpr ⟨y,(C y).closed_middle (subset_closure hm),ha y⟩
  · apply (P.ofType_iff _ _).mp
    exact ⟨fun j p hj => hu.1 (a j) p hj.2,
      fun j k p hj hk => hu.2 (a j) (a k) p hj.2 hk.2⟩

namespace Cover
variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [NeZero r]
  (P : Cover D n U) (hi : ClosedEmbedding.Presentation i)
  (bx : AX.Pure (n+r)) (by' : A.Pure n) (h : D.Transverse bx)
  (cov : iSup U = ⊤)

include hi by' h cov in
theorem type_iff (m : ℕ) : HasType i D.s (m+1) ↔ ∃ u, P.AmbientType (m+1) u := by
  refine ⟨fun hw => ?_,fun ⟨_,hu⟩ => P.hasType cov hu⟩
  obtain ⟨E,V,Q,cv,u,hu⟩ := realize_type D hi bx by' h hw
  exact (P.ambient_type_iff hi m).mpr ((P.mixed_type_iff E Q cov cv m).mpr
    ((Q.ambient_type_iff hi m).mp ⟨u,hu⟩))

include hi by' h cov in
theorem infinite_iff : InfiniteType i D.s ↔ P.AmbientInfinite := by
  constructor
  · rintro hw (_|m) hl
    · exact False.elim (lt_irrefl _ hl)
    exact (P.type_iff hi bx by' h cov m).mp (hw _ hl)
  · intro hw m hl
    obtain ⟨u,hu⟩ := hw m hl
    exact P.hasType cov hu

end Cover

end
end KT3.CI
#print axioms KT3.CI.realize_type
#print axioms KT3.CI.Cover.type_iff
#print axioms KT3.CI.Cover.infinite_iff
