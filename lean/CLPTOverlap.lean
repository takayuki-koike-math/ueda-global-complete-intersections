import CLPTWindow

/-! # From a normalized jet to a compatible pair of polar sections -/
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
set_option maxHeartbeats 900000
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

open KT3.IdealSequence KT3.SerreRestriction.StepTwo
open KT3.ResidueStalks.VolumeFrame (shrink)
namespace CLPT
variable {P : ProductCover i U n} {N : Edges U Torus} {u : J → X → ℂ} {d : ℕ}

namespace Window
variable {e : Frame M V} {e' : Frame M W} {p' y : Y}
    (D : Window P u j e p) (E : Window P u k e' p')
    (hI : Modules.FiniteLocallyFree (sheaf i))

theorem overlap (hi : ClosedEmbedding.Presentation i)
    (hu : P.JetSystem N d u) (hj : i.val.base y ∈ D.W) (hk : i.val.base y ∈ E.W)
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base y),
      ratio e e' x = (transition N j k y)⁻¹ ^ d) :
    Jet.Order AX (i.val.base y) (Atlas.extend (eqn D.ideal)) (d+1)
      (fun x => D.read hI d x - ratio (D.frame hI d) (E.frame hI d) x * E.read hI d x) := by
  have o := P.clpt_overlap hi hu ((P.trace j y).mp (D.right hj)) ((P.trace k y).mp (E.right hk))
    (D.good _ hj) (E.good _ hk) (D.unit _ hj) (E.unit _ hk)
    (D.W.isOpen.eventually_mem hj |>.mono fun x hx => D.formula x hx)
    (E.W.isOpen.eventually_mem hk |>.mono fun x hx => E.formula x hx)
  obtain ⟨g,hg,ho⟩ := o
  refine ⟨g,hg,?_⟩
  have h := ResidueStalks.Patch.eqn_shrink (P.frame j) D.right hj
  filter_upwards [he,ho,h,D.W.isOpen.eventually_mem hj,E.W.isOpen.eventually_mem hk]
    with x h1 h2 h3 h4 h5
  change Atlas.extend (eqn D.ideal) x = P.w j x at h3
  rw [D.read_eq hI d h4,E.read_eq hI d h5,h3,frame,frame,pole_ratio hI _ _ _ _ d h4 h5,
    base,base,ideal,ideal,ratio_restrict e e' D.left E.left h4 h5,
    ratio_restrict (P.frame k) (P.frame j) E.right D.right h5 h4,h1]
  exact h2

end Window

end CLPT
end
end KT3.CI
#print axioms KT3.CI.CLPT.Window.overlap
