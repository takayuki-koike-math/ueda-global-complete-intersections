import LinearGluing
import LinearInverseJets
import LinearSeries

/-! # Inversion with parameters and linearization of the convergent formal system -/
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

theorem Cover.Linearized.flatOn {P : Cover D n U} {u : J → X → H r} {l : J → X → ℂ}
    (h : P.Linearized T u l) : ∃ W : Opens X, W ≤ T ∧ (∀ p, i.val.base p ∈ W) ∧ FlatOn D.M W := by
  obtain ⟨_,_,W,b,hw,hs,_,he⟩ := h
  exact ⟨iSup W,iSup_le hs,hw,flat_of_frames D.inv W b (fun x => Opens.mem_iSup.mp x.property)
    (fun j k x _ hj hk => (he j k x hj hk).1)⟩

namespace Selection
variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    {D : LineAtlas i (r+1)} (S : Selection D (n+1) T)
    {F : Coefficients S.base (Fin (r+1))}

def innerCover : Cover D (n+1) S.inner := S.main.shrink S.inside

/-- Both inverse identities hold on neighborhoods with moving base point.
The ambient coordinates use exactly that inverse, and the new frame uses
the convergent scalar series evaluated at those same coordinates. -/
def Realizes (F : Coefficients S.base (Fin (r+1)))
    (u : System (Fin S.count) (Fin (r+1)) Y) : Prop :=
  Inverse A S.inner (seriesMap F) u ∧
  (∀ j p, p ∈ S.inner j → ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0),
    seriesMap F j z.1 (u j z.1 z.2) = z.2 ∧ u j z.1 (seriesMap F j z.1 z.2) = z.2) ∧
  (∀ m, OfType A S.innerCover.changes.coordinates m u) ∧
  S.innerCover.Linearized T (S.innerCover.toAmbient u) (S.innerCover.evaluate (seriesFactor F) u)

theorem realize_inverse [T2Space X] (hi : ClosedEmbedding.Presentation i)
    (nt : NonTorsion i D.inv) (hf : S.main.Equations F) (hc : S.Converges F)
    (ht : ∀ y, i.val.base y ∈ T) :
    ∃ u, S.Realizes F u := by
  have h := S.series_data hi nt hf hc
  have hb : ∀ j, Tangent A (S.inner j) (seriesMap F j) := fun j => (h j).1
  obtain ⟨u,hu⟩ := inverse_system hb
  have hm (m : ℕ) : OfType A S.innerCover.changes.coordinates m u :=
    S.main.ofType_inverse S.inside (S.main.formal_of_equations hi hf) hb hu
      (fun j y hy => ((h j).2 y hy).1 m)
  have he := S.innerCover.exact_of_types hi hm
  have hl := S.innerCover.inverse_unit (l := seriesFactor F) hb hu
    (fun j y hy => ((h j).2 y hy).2)
  refine ⟨u,hu,?_,hm,S.innerCover.linearized hi S.inner_cov ht he hl⟩
  intro j y hy
  exact (patch_identity (hb j) (hu j).1 hy
    (fun p hp => ((hu j).2 p hp).mono fun _ e => e.1)).and
    (patch_identity (hu j).1 (hb j) hy (fun p hp => ((hu j).2 p hp).mono fun _ e => e.2))

end Selection

end
end KT3.CI
#print axioms KT3.CI.Cover.Linearized.flatOn
#print axioms KT3.CI.Selection.realize_inverse
