import DolbeaultDivision
import CanonicalExt

/-! # Connecting morphism from a lifted Dolbeault form along a closed embedding -/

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

private theorem project_as (b : AX.Pure m) (e : M ≅ E.sheaf) (q : ℕ) (z : Cocycles E m q) :
    letI := b.charted
    letI := b.real ∞
    let D := diagramA (dualPresentation E) b m
    Realized.extComparison D (primitivesA (dualPresentation E) b m) (identify b e) q
      (Underlying.compare (Serre.twist b M) q (project e b q z)) =
    classOf D.δ D.sq q z := by
  let := b.charted
  let := b.real ∞
  dsimp only [identify, dualPresentation]
  exact project_ext b e q z

variable (R : Sequence (b := b) (c := c) i e t u ι p)

/-- The value of the Ext boundary on an individual lift. The hypotheses impose
no surjectivity of the residue map on all smooth forms. -/
theorem Sequence.boundary (q : ℕ) (θ : Cocycles F n q)
    (a : (dualPresentation T).Form ⊤ m q) (ha : R.res.onOpen q ⊤ a = θ.val)
    (w : Cocycles E m (q+1))
    (hw : R.incl.onOpen (q+1) ⊤ w.val = (dualPresentation T).dbar ⊤ m q a) :
    project e b (q+1) w = ResidueCohomology.boundary hs q
      ((ImageComparison.equivalence hi (Serre.twist c N) q).symm (project u c q θ)) := by
  let := b.charted
  let := c.charted
  let := b.real ∞
  let := c.real ∞
  let D := diagramA (dualPresentation E) b m
  let B := diagramA (dualPresentation T) b m
  let G := diagramA (dualPresentation F) c n
  let d := primitivesA (dualPresentation E) b m
  let l := primitivesA (dualPresentation T) b m
  let g := primitivesA (dualPresentation F) c n
  let j := ImageComparison.equivalence hi (Serre.twist c N) q
  let y := project u c q θ
  let x := Underlying.compare (ImageComparison.direct i (Serre.twist c N)) q (j.symm y)
  have hx : ImageComparison.raw i (Serre.twist c N) q x = Underlying.compare (Serre.twist c N) q y :=
    (ImageComparison.apply_compare hi (Serre.twist c N) q (j.symm y)).symm.trans
      (congrArg (Underlying.compare (Serre.twist c N) q) (j.apply_symm_apply y))
  have hz : Realized.extComparison G g (identify c u) q
      (ImageComparison.raw i (Serre.twist c N) q x) = classOf G.δ G.sq q θ :=
    (congrArg (Realized.extComparison G g (identify c u) q) hx).trans (project_as c u q θ)
  apply (Underlying.compare (Serre.twist b M) (q+1)).injective
  apply (Realized.extComparison D d (identify b e) (q+1)).injective
  refine (project_as b e (q+1) w).trans ?_
  refine Eq.trans ?_ (congrArg (Realized.extComparison D d (identify b e) (q+1))
    (Underlying.compare_δ hs q (j.symm y))).symm
  symm
  exact ResidueBoundaryLift.compared_lift (D := D) (B := B) (R := G)
    (M := underlying (Serre.twist b M)) (L := underlying (Serre.twist b L))
    (N := underlying (Serre.twist c N))
    (ι := (Underlying.forgetAb _).map ι) (r := (Underlying.forgetAb _).map p)
    R.incl.along R.res.along (Underlying.forgetExact hs) hi.closed
    (identify b e) (identify b t) (identify c u)
    (R.incl.augments e t _ R.incl_hol) (R.res.augments t u _ R.res_hol)
    R.comp d l g q θ a ha w hw x hz

end
end KT3.DolbeaultExt

#print axioms KT3.DolbeaultExt.Sequence.boundary
