import DolbeaultMapCycle
import CanonicalExt
import ANNS.ChapterII.LocalDRPullExt
import ANNS.ChapterII.FlatSequenceIdentity

/-! # Naturality of twisted Dolbeault representatives in sheaf cohomology -/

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
    {e : M ≅ E.sheaf} {t : L ≅ T.sheaf} {u : N ≅ F.sheaf}

section
open scoped Manifold
variable {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
    [ChartedSpace B X] [ChartedSpace C Y]
    [IsManifold 𝓘(ℝ,B) ∞ X] [IsManifold 𝓘(ℝ,C) ∞ Y]
    {D : Diagram B X} {G : Diagram C Y} {f : Y ⟶ X}
    {S : AbSheaf X} {H : AbSheaf Y}

private theorem restrict_square (φ : Diagram.Along f D G) (l : D.flat ≅ S) (v : G.flat ≅ H)
    (a : S ⟶ (push f).obj H) (h : ResidueBoundaryLift.Augments φ l v a) :
    l.hom ≫ a = φ.coefficient ≫ (push f).map v.hom := by
  have hs : a ≫ (push f).map v.inv = l.inv ≫ φ.coefficient := by
    ext U x
    apply G.value_injective (pre f U.unop)
    exact (h U.unop x).symm.trans (φ.onFlat_value U.unop (l.inv.hom.app U x)).symm
  rw [← cancel_mono ((push f).map v.inv), Category.assoc, hs, l.hom_inv_id_assoc,
    Category.assoc, ← (push f).map_comp, v.hom_inv_id, (push f).map_id, Category.comp_id]

private theorem extends_class (φ : Diagram.Along f D G) (l : D.flat ≅ S) (v : G.flat ≅ H)
    (a : S ⟶ (push f).obj H) (h : ResidueBoundaryLift.Augments φ l v a)
    (d : D.Primitives) (g : G.Primitives) (q : ℕ)
    (w : ANNS.NonnegativeCohomology.cycles D.δ q)
    (y : ANNS.NonnegativeCohomology.cycles G.δ q)
    (hy : φ.onOpen q ⊤ w.val = y.val)
    (x : Comparison.Hs S q) (z : Comparison.Hs H q)
    (hx : Realized.extComparison D d l q x = classOf D.δ D.sq q w)
    (hz : Realized.extComparison G g v q z = classOf G.δ G.sq q y) :
    z = pullSheaf f a q x := by
  apply (Realized.extComparison G g v q).injective
  refine hz.trans ?_
  symm
  refine (φ.ext_natural l v a (restrict_square φ l v a h) d g q x).trans ?_
  refine (congrArg (φ.induced q) hx).trans ?_
  refine (cohomologyMap_classOf D.δ D.sq G.δ G.sq φ.onSections φ.comm_top q w).trans ?_
  exact congrArg (classOf G.δ G.sq q) (Subtype.ext hy)
end

private theorem project_class (b : AX.Pure m) (e : M ≅ E.sheaf) (q : ℕ) (z : Cocycles E m q) :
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

/-- Naturality of the Ext realization for any base map, from the degree-zero
compatibility on holomorphic sections. -/
theorem FormMap.project_pull {f : Y ⟶ X} (P : FormMap f b c E F)
    (a : underlying (Serre.twist b M) ⟶ (push f).obj (underlying (Serre.twist c N)))
    (ha : P.OnHolomorphic e u a) (q : ℕ) (w : Cocycles E m q) :
    Underlying.compare (Serre.twist c N) q (project u c q (P.mapCycle q w)) =
      pullSheaf f a q (Underlying.compare (Serre.twist b M) q (project e b q w)) := by
  let := b.charted
  let := c.charted
  let := b.real ∞
  let := c.real ∞
  let D := diagramA (dualPresentation E) b m
  let G := diagramA (dualPresentation F) c n
  let d := primitivesA (dualPresentation E) b m
  let g := primitivesA (dualPresentation F) c n
  let φ := P.along
  exact extends_class (D := D) (G := G)
    (S := underlying (Serre.twist b M)) (H := underlying (Serre.twist c N))
    φ (identify b e) (identify c u) a (P.augments e u a ha) d g q
    w (P.mapCycle q w) rfl _ _ (project_class b e q w) (project_class c u q (P.mapCycle q w))

omit [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] in
private theorem restrict_map {f : Y ⟶ X} {S : AbSheaf X} {H : AbSheaf Y}
    (a : S ⟶ (push f).obj H) (q : ℕ) (x : Comparison.Hs S q) :
    pullSheaf f a q x =
      pullSheaf f (G := H) (𝟙 ((push f).obj H)) q (Sheaf.H.map a q x) := by
  have h := pullSheaf_square f a (G' := H) (𝟙 _) a (𝟙 H)
    (by rw [Category.comp_id, (push f).map_id, Category.comp_id]) x
  rwa [Comparison.map_id,eq_comm] at h

variable (R : Sequence (b := b) (c := c) i e t u ι p)

omit [CompactSpace Y] [T2Space Y] in
theorem Sequence.project_incl (q : ℕ) (w : Cocycles E m q) :
    project t b q (R.incl.mapCycle q w) =
      ResidueCohomology.induced (A := AX) ι q (project e b q w) := by
  apply (Underlying.compare (Serre.twist b L) q).injective
  refine (R.incl.project_pull (e := e) (u := t) ((Underlying.forgetAb _).map ι)
    R.incl_hol q w).trans ?_
  refine (LinearPull.pullSheaf_map ((Underlying.forgetAb _).map ι) q _).trans ?_
  exact (Underlying.compare_natural ι q (project e b q w)).symm

theorem Sequence.project_res (q : ℕ) (v : Cocycles T m q) :
    project u c q (R.res.mapCycle q v) = ImageComparison.equivalence hi (Serre.twist c N) q
      (ResidueCohomology.induced (A := AX) p q (project t b q v)) := by
  apply (Underlying.compare (Serre.twist c N) q).injective
  refine (R.res.project_pull (e := t) (u := u) ((Underlying.forgetAb _).map p)
    R.res_hol q v).trans ?_
  refine (restrict_map (X := X) (Y := Y) (f := i.val.base) (H := underlying (Serre.twist c N))
    ((Underlying.forgetAb _).map p) q _).trans ?_
  rw [ImageComparison.apply_compare]
  exact congrArg (ImageComparison.raw i (Serre.twist c N) q)
    (Underlying.compare_natural p q (project t b q v)).symm

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.FormMap.project_pull
#print axioms KT3.DolbeaultExt.Sequence.project_incl
#print axioms KT3.DolbeaultExt.Sequence.project_res