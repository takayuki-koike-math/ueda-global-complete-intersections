import CIAtlasChanges
import Lemma24Ideal

/-! # Recovering all the hypotheses of Lemma 2.4 from the restricted line -/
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


open AnalyticGeometry FlatPicard Descent Descent.Frame AnalyticGeometry.Cartier.Pullback

/-- The restricted Picard class has infinite order. -/
def NonTorsion (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (hM : Modules.Invertible M) : Prop :=
  ∀ d : ℕ, 0 < d → d • Intersection.restrictLine i (lineClass M hM) ≠ 0

namespace Cover
variable (P : Cover D n U) (cov : iSup U = ⊤)

theorem characters (nt : NonTorsion i D.inv) (d : ℕ) (hd : 0 < d) :
    Cech.classOf cov (negative P.N d) (negative_closed (P.coherent cov).closed d) ≠ 0 := by
  rw [negative_class cov (P.coherent cov).closed d,neg_ne_zero]
  intro he
  apply nt d hd
  rw [← D.cls P.g P.sub cov,← map_nsmul]
  change d • Cech.classOf cov (D.edges P.g P.sub) _ = 0 at he
  exact (congrArg (sheafI A.object) he).trans (map_zero _)

variable [CompactSpace Y] [ConnectedSpace Y] [NeZero r]

include cov in
theorem formal (nt : NonTorsion i D.inv)
    (h : IdealInfinite A P.changes.coordinates) :
    (∃! F, Formal A P.changes.coordinates F) ∧
      ∀ F, Formal A P.changes.coordinates F → IdealStages A P.changes.coordinates F := by
  have cl := (P.coherent cov).closed
  have neg := P.characters cov nt
  obtain ⟨F,hF⟩ := formal_exists cov cl neg ((ideal_infinite_iff P.changes.hol).mp h)
  refine ⟨⟨F,hF,fun _ hg => formal_unique cov cl neg hg hF⟩,?_⟩
  intro G hg
  apply Compatible.ideal P.changes.hol
  intro m
  obtain ⟨u,hu⟩ := open_stage hg m
  refine ⟨u,hu,?_⟩
  intro d le v hv j p hj
  exact close_near (hu.1.tangent j) (hv.tangent j)
    (fun _ hy => same_order cov cl neg hu.1 (hv.lower le) hy) hj

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.characters
#print axioms KT3.CI.Cover.formal
