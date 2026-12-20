import PoleRepresentatives
import DolbeaultMapNatural

/-! # Realization of every residue class by the trace of a smooth pole form -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open LocalDeRham Ringed ANNS.NonnegativeCohomology
open KT3.CanonicalDual
open scoped ContDiff
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n r s k : ℕ}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {M L : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E : HolBundle.Object AX r} {T : HolBundle.Object AX k} {F : HolBundle.Object A s}
    {b : AX.Pure m} {c : A.Pure n} {i : A.object ⟶ AX.object}
    (hi : ClosedEmbedding.Presentation i)
    {ι : Serre.twist b M ⟶ Serre.twist b L}
    {p : Serre.twist b L ⟶ ImageComparison.direct i (Serre.twist c N)}
    {z : ι ≫ p = 0} (hs : (ShortComplex.mk ι p z).ShortExact)
    {e : M ≅ E.sheaf} {t : L ≅ T.sheaf} {u : N ≅ F.sheaf}


variable (R : Sequence (b := b) (c := c) i e t u ι p)

theorem Sequence.realize_with (q : ℕ) (y : Serre.Group A (Serre.twist c N) q)
    (w : Cocycles E m (q+1)) (hw : project e b (q+1) w = Sequence.delta hi hs q y) :
    ∃ (s : (dualPresentation T).Form ⊤ m q) (θ : Cocycles F n q),
      R.incl.onOpen (q+1) ⊤ w.val = (dualPresentation T).dbar ⊤ m q s ∧
      R.res.onOpen q ⊤ s = θ.val ∧ project u c q θ = y := by
  obtain ⟨a,ha⟩ := R.primitive_of_class hi hs q y w hw (R.project_incl (q+1) w)
  exact R.repair hi hs q y w hw a ha (R.project_res hi q)

include R in
theorem Sequence.realize (q : ℕ) (y : Serre.Group A (Serre.twist c N) q) :
    ∃ (w : Cocycles E m (q+1)) (s : (dualPresentation T).Form ⊤ m q) (θ : Cocycles F n q),
      R.incl.onOpen (q+1) ⊤ w.val = (dualPresentation T).dbar ⊤ m q s ∧
      R.res.onOpen q ⊤ s = θ.val ∧ project u c q θ = y ∧
      project e b (q+1) w = Sequence.delta hi hs q y := by
  obtain ⟨w,hw⟩ := onto e b (q+1) (Sequence.delta hi hs q y)
  obtain ⟨s,θ,ha,hθ,hy⟩ := R.realize_with hi hs q y w hw
  exact ⟨w,s,θ,ha,hθ,hy,hw⟩

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.Sequence.realize_with
#print axioms KT3.DolbeaultExt.Sequence.realize
