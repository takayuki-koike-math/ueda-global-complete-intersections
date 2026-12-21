import LinearAllOrders
import LinearRealize
import LinearRescale
import LinearInverseUnit
import CIOverlapNeighborhood

/-! # Simultaneous unit and transition identities on ambient open sets -/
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


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

namespace Cover
variable (P : Cover D n U) {u : J → X → H r} {l : J → X → ℂ}

/-- The normal coordinates and the rescaling function on an actual open set. -/
structure Correct (u : J → X → H r) (l : J → X → ℂ) (j : J) (x : X) : Prop where
  mem : x ∈ D.G (P.g j)
  regular : AX.Good (u j) x
  defines : u j x = 0 ↔ x ∈ Set.range i.val.base
  good : AX.Good (l j) x
  nz : l j x ≠ 0
  correction : D.w (P.g j) x = l j x • u j x
  onBase : ∀ y, i.val.base y = x → y ∈ U j ∧ l j x = 1

theorem simultaneous [T2Space X] [T2Space Y] [CompactSpace Y] [Fintype J]
    (hi : ClosedEmbedding.Presentation i) (cov : iSup U = ⊤) (ht : ∀ y, i.val.base y ∈ T)
    (hu : P.Exact u) (hl : P.UnitGerms u l) :
    ∃ W : J → Opens X, (∀ y, i.val.base y ∈ iSup W) ∧ (∀ j, W j ≤ T) ∧
      (∀ j x, x ∈ W j → P.Correct u l j x) ∧
      ∀ j k x, x ∈ W j → x ∈ W k → ∃ t : ℂ, ‖t‖ = 1 ∧ u j x = t • u k x := by
  obtain ⟨R,hr,he,hg⟩ := P.defining_neighborhood hi hu.1
  have hf (j : J) (p : Y) (hp : p ∈ U j) :
      ∀ᶠ x in 𝓝 (show X from i.val.base p), x ∈ T ∧ P.Correct u l j x := by
    obtain ⟨ha,hb,hc⟩ := hl j p hp
    filter_upwards [T.isOpen.eventually_mem (ht p),(R j).isOpen.eventually_mem
      ((he j p).mpr hp),ha.near,ha.continuousAt.eventually_ne (ne_of_eq_of_ne hb one_ne_zero :
        l j (i.val.base p) ≠ 0),hc] with x hx hx' h1 h2 h3
    refine ⟨hx,hr j hx',(hg j x hx').1,(hg j x hx').2,h1,h2,h3,?_⟩
    rintro y rfl
    have hy := (he j y).mp hx'
    exact ⟨hy,(hl j y hy).2.1⟩
  have ho (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
      ∀ᶠ x in 𝓝 (show X from i.val.base p), ∃ t : ℂ, ‖t‖ = 1 ∧ u j x = t • u k x := by
    filter_upwards [hu.2 j k p hj hk] with x hx
    refine ⟨transition P.N j k p,?_,hx⟩
    rw [P.read hj hk]
    exact D.unit _ _ _ (P.sub j p hj) (P.sub k p hk)
  have hi' : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  obtain ⟨W,hw,h1,h2⟩ := KT3.Linearization.realize hi'.continuous hi'.injective U cov
    (fun j x => x ∈ T ∧ P.Correct u l j x)
    (fun j k x => ∃ t : ℂ, ‖t‖ = 1 ∧ u j x = t • u k x) hf ho
  exact ⟨W,hw,fun j x hx => (h1 j x hx).1,fun j x hx => (h1 j x hx).2,h2⟩

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.simultaneous
