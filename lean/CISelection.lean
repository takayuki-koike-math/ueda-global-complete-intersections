import CIProductDomains
import CIOverlapProduct
import CITransverse
import CIAtlas

/-! # Simultaneous choice of matched frames and nested products -/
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
open KT3.VectorJet Set
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


/-- A family of products with the actual sections in a common frame.
T is any prescribed ambient neighborhood, for example a tube. -/
structure Selection (D : LineAtlas i r) (n : ℕ) (T : Opens X) where
  count : ℕ
  g : Fin count → Y
  injective : Function.Injective g
  R : ℝ
  pos : 0 < R
  prod : ∀ j, Product i n r (g j) (D.G (g j) ⊓ T) (D.w (g j))
  width : ∀ j, R < (prod j).box.r
  inner_cov : (⨆ j, (prod j).inner) = ⊤
  middle_cov : (⨆ j, (prod j).middle) = ⊤
  outer_cov : (⨆ j, (prod j).outer) = ⊤

variable {T : Opens X}

theorem select [CompactSpace Y] [T2Space Y] (D : LineAtlas i r)
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (h : D.Transverse bx) (ht : ∀ p, i.val.base p ∈ T) :
    Nonempty (Selection D n T) := by
  have hprod (p : Y) : Nonempty (Product i n r p (D.G p ⊓ T) (D.w p)) :=
    product_at hi bx by' p ⟨D.center p,ht p⟩ (D.good (D.center p)) (D.zeros h p) (D.surj h p)
  let F := fun p => Classical.choice (hprod p)
  obtain ⟨m,g,R,hR,hw,ci,cm,co,hg⟩ := select_products F
  exact ⟨⟨m,g,hg,R,hR,fun j => F (g j),hw,ci,cm,co⟩⟩

namespace Selection
variable (S : Selection D n T)

abbrev large (j : Fin S.count) := (S.prod j).outer
abbrev base (j : Fin S.count) := (S.prod j).middle
abbrev inner (j : Fin S.count) := (S.prod j).inner
abbrev domain (j : Fin S.count) := (S.prod j).domain (S.width j)

theorem domain_sub (j : Fin S.count) : S.domain j ≤ T :=
  ((S.prod j).domain_extension (S.width j)).trans ((S.prod j).extension_le.trans inf_le_right)

theorem equations (j : Fin S.count) :
    (fun x => (Slice.first n r ((S.prod j).c x),D.w (S.g j) x)) '' (S.domain j : Set X) =
      ((S.prod j).d '' (S.base j : Set Y)) ×ˢ Metric.ball (0 : H r) S.R :=
  (S.prod j).prescribed_image (S.width j)

variable [T2Space Y]

theorem domain_trace (j : Fin S.count) (y : Y) :
    i.val.base y ∈ S.domain j ↔ y ∈ S.base j :=
  (S.prod j).domain_trace (S.width j) S.pos y

theorem small (j : Fin S.count) : closure (S.base j : Set Y) ⊆ (S.large j : Set Y) :=
  (S.prod j).closed_middle

theorem inside (j : Fin S.count) : closure (S.inner j : Set Y) ⊆ (S.base j : Set Y) :=
  (S.prod j).closed_inner

def atlas : Cover D n S.large where
  g := S.g
  sub j _ h := ((S.prod j).inside h).1
  chart j := (S.prod j).patch
  normal j _ h := (S.prod j).normal h

end Selection

end
end KT3.CI
#print axioms KT3.CI.select
#print axioms KT3.CI.Selection.domain_sub
#print axioms KT3.CI.Selection.equations
#print axioms KT3.CI.Selection.domain_trace
#print axioms KT3.CI.Selection.small
#print axioms KT3.CI.Selection.inside
#print axioms KT3.CI.Selection.atlas
