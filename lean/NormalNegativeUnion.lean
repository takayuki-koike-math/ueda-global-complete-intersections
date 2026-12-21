import FlatUnion

/-! # A flat extension with prescribed transitions on the patches -/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle FiberExpansion
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.FlatPicard
noncomputable section
open KT3.FlatExtension AnalyticGeometry.Adjunction
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {J : Type} {U : J → Opens Y} {W : J → Opens X}
    {f : Y → X} (hf : A.Regular AX f) (h : ∀ j p, f p ∈ W j ↔ p ∈ U j)
    (cov : iSup U = ⊤) (L : HolBundle.Object A 1) (M : Edges W Torus) (cl : Cech.Closed M)

/-- The specified representative on the ambient patches is realized exactly. -/
theorem fromEdges
    (hn : sheafI A.object (Cech.classOf cov (FlatTrace.restrict (base hf) h M)
      (FlatTrace.closed _ h M cl)) = Line.cl L) :
    ∃ (D : OnUnion hf h cov L) (B : Parallel D.line (covers W)),
      inflate W B.edge = M := by
  let g := FlatExtension.inclusion W
  let H : ∀ j p, g p ∈ W j ↔ p ∈ patches W j := fun _ _ => Iff.rfl
  let b := FlatTrace.restrict g H M
  have hb : Cech.Closed b := FlatTrace.closed g H M cl
  let z := Cech.classOf (covers W) b hb
  let F := realize (atlas AX W) z
  have hz : sheafI (atlas AX W).object z = Line.cl F := (realize_class _ z).symm
  have he : Isomorphic (F.data.pullObject (into hf h cov)) L := by
    apply (Line.eq_iff _ _).mp
    refine (pull_class (into hf h cov) F hz).trans ?_
    have e := class_restrict (along (base hf) h cov) (W := patches W) h cov (covers W) b hb
    exact (congrArg (sheafI A.object) e.symm).trans hn
  exact ⟨⟨F,realize_flat _ z,he⟩,⟨b,frames F _ hb hz,presents F _ hb hz⟩,rfl⟩

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.fromEdges
