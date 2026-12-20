import DolbeaultDivision

/-! # Action of a Dolbeault form map on cocycles -/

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
set_option maxHeartbeats 430000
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

def FormMap.mapCycle {f : Y ⟶ X} (P : FormMap f b c E F) (q : ℕ)
    (w : Cocycles E m q) : Cocycles F n q :=
  ⟨P.onOpen q ⊤ w.val, by
    have h : (dualPresentation E).dbar ⊤ m q w.val = 0 := w.property
    exact (P.comm q ⊤ w.val).symm.trans
      ((congrArg (P.onOpen (q+1) ⊤) h).trans (map_zero _))⟩

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.FormMap.mapCycle