import LinearFrameNear
import ANNS.ChapterIII.KodairaOpenJet

/-! # The unitary flat restriction as an ANNS sheaf on an open neighborhood -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {a b c p : Y} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}


open AnalyticGeometry.Potentials.FlatLines AnalyticGeometry.Cartier.Pullback
open KodairaEmbedding.AlongOpen
attribute [local instance] OrderedCech.has_ext

/-- The open submanifold uses the restricted complex atlas and the actual
inverse image of M as a sheaf of modules. -/
def FlatOn (M : Modules.Mod AX.object.space.toRingedSpace) (V : Opens X) : Prop :=
  SpaceBundle.Flat.definition_2_123 (AX.openAtlas V).object
    (FlatIdeal.pull (Y := TopCat.of V) (A := AX.openAtlas V) (incl AX V) M) 1

theorem flat_of_frames {V : Opens X} (hM : Modules.Invertible M)
    (G : J → Opens X) (f : ∀ j, Frame M (G j)) (cov : ∀ x : V, ∃ j, x.val ∈ G j)
    (h : ∀ j k (x : X), x ∈ V → x ∈ G j → x ∈ G k → ‖ratio (f j) (f k) x‖ = 1) :
    FlatOn M V := by
  choose a ha using cov
  let AX' := AX.openAtlas V
  let l := incl AX V
  let L : LineAtlas (Y := TopCat.of V) (A := AX') l 1 :=
    { M := M
      inv := hM
      s := fun _ => 0
      G x := G (a x)
      frame x := f (a x)
      center := ha
      unit x y z := h (a x) (a y) z.val z.property }
  let W := fun p : V => FlatIdeal.pre (Y := TopCat.of V) (A := AX') l (G (a p))
  have ht : iSup W = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,ha x⟩
  have hs : ∀ j p, p ∈ W j → l.val.base p ∈ L.G (id j) := fun _ _ hx => hx
  apply (sheaf_image_iff (R := AX'.object)
    (FramePullback.invertible (ringed l) hM)).mp
  refine ⟨_,(L.cls id hs ht).trans ?_⟩
  exact Intersection.restrict_apply l hM

theorem FlatNear.restrict (h : FlatNear i M) (hM : Modules.Invertible M) :
    ∃ V : Opens X, (∀ y, i.val.base y ∈ V) ∧ FlatOn M V := by
  obtain ⟨G,f,hg,hu⟩ := h
  exact ⟨iSup G,fun y => Opens.mem_iSup.mpr ⟨y,hg y⟩,
    flat_of_frames hM G f (fun x => Opens.mem_iSup.mp x.property) (fun j k x _ => hu j k x)⟩

end
end KT3.CI
#print axioms KT3.CI.flat_of_frames
#print axioms KT3.CI.FlatNear.restrict
