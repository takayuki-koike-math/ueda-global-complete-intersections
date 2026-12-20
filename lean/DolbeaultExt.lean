import ResidueBoundaryLift
import CanonicalDual

/-! # Twisted Dolbeault representatives and the actual Ext comparison

We work with Ωⁿ ⊗ Mᵛ as in Serre duality. The comparison below is uniform in
M so that it applies both to the trivial line and to the ideal of the divisor.
-/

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
set_option maxRecDepth 7800
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n r s : ℕ}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {M : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E : HolBundle.Object AX r} {F : HolBundle.Object A s}
    (b : AX.Pure m) (c : A.Pure n) (e : M ≅ E.sheaf) (u : N ≅ F.sheaf)

abbrev underlying {Z : TopCat.{0}} {B : Atlas Z} (L : Serre.Coefficients B) : AbSheaf Z :=
  (Underlying.forgetAb (structureSheaf B.object)).obj L

def modelIso {p : ℕ} {G : HolBundle.Object AX s}
    (C : E.data.Encoding G.data p) (l : M ≅ G.sheaf) :
    additiveSheaf E.data b p ≅ underlying M :=
  (additiveIso b C).symm ≪≫ (Underlying.forgetAb _).mapIso l.symm

theorem comparison_ext {p : ℕ} {G : HolBundle.Object AX s} (C : E.data.Encoding G.data p)
    (l : M ≅ G.sheaf) (q : ℕ) (z : Dol E.data p q) :
    Underlying.via (coeff E.data b p) (modelIso (E := E) (G := G) b C l) q
      ((ordinaryA E.data b p q).symm z) =
    Underlying.compare _ q (Serre.comparison b (E := E) (F := G) C l q z) := by
  let a := (additiveIso b C).inv
  let v := (ordinaryA E.data b p q).symm z
  let t := Underlying.compare (coeff E.data b p) q v
  let y := (Underlying.compare G.sheaf q).symm (Sheaf.H.map a q t)
  change Sheaf.H.map (a ≫ (Underlying.forgetAb _).map l.inv) q t =
    Underlying.compare _ q ((Underlying.D _ q).map l.inv y)
  rw [Underlying.compare_natural, ← BaseMap.map_compose]
  exact congrArg (Sheaf.H.map _ q)
    ((Underlying.compare G.sheaf q).apply_symm_apply _).symm

def identify : additiveSheaf (dualPresentation E) b m ≅ underlying (Serre.twist b M) :=
  modelIso (E := Dual.bundle E.data) (G := Tangent.valued b m (Dual.bundle E.data)) b
    (Tangent.omegaEncoding b m (Dual.bundle E.data)) (Serre.twistSheaf b e)

theorem ordinary_ext (q p : ℕ) {K : AbSheaf X}
    (a : additiveSheaf E.data b p ≅ K) (y : Dol E.data p q) :
    letI := b.charted
    letI := b.real ∞
    Realized.extComparison (diagramA E.data b p)
      (primitivesA E.data b p) a q (Underlying.via (coeff E.data b p) a q
        ((ordinaryA E.data b p q).symm y)) = y := by
  let := b.charted
  let := b.real ∞
  let D := diagramA E.data b p
  exact (Realized.ext_input D (primitivesA E.data b p) a q
    ((ordinaryA E.data b p q).symm y)).trans ((ordinaryA E.data b p q).apply_symm_apply y)

theorem read_ext {p : ℕ} {G : HolBundle.Object AX s}
    (C : E.data.Encoding G.data p) (l : M ≅ G.sheaf) (q : ℕ) (y : Dol E.data p q) :
    letI := b.charted
    letI := b.real ∞
    Realized.extComparison (diagramA E.data b p) (primitivesA E.data b p)
      (modelIso (E := E) (G := G) b C l) q
      (Underlying.compare M q (Serre.comparison b (E := E) (F := G) C l q y)) = y := by
  let := b.charted
  let := b.real ∞
  let a := modelIso (E := E) (G := G) b C l
  let g := Realized.extComparison (diagramA E.data b p) (primitivesA E.data b p) a q
  exact (congrArg g (comparison_ext (E := E) (G := G) b C l q y).symm).trans
    (ordinary_ext (E := E) b q p a y)

def encodeTwist (U : Opens X) (t : (underlying (Serre.twist b M)).obj.obj (op U)) :
    (dualPresentation E).Form U m 0 :=
  (Tangent.omegaEncoding b m (Dual.bundle E.data)).toForm U
    ((Tangent.valued b m (Dual.bundle E.data)).data.fromSheaf U
      ((Serre.twistSheaf b e).hom.val.app (op U) t))

theorem encodeTwist_eq (U : Opens X) (t : (underlying (Serre.twist b M)).obj.obj (op U)) :
    letI := b.charted
    letI := b.real ∞
    (diagramA (dualPresentation E) b m).value (U := U)
      ((identify b e).inv.hom.app (op U) t) = encodeTwist b e U t := by
  let := b.charted
  let := b.real ∞
  exact read_encode b (Tangent.omegaEncoding b m (Dual.bundle E.data)) U
    ((Tangent.valued b m (Dual.bundle E.data)).data.fromSheaf U
      ((Serre.twistSheaf b e).hom.val.app (op U) t))

variable (f : Y ⟶ X)

/-- Open-set maps between the actual Dolbeault complexes. -/
structure FormMap (b : AX.Pure m) (c : A.Pure n)
    (E : HolBundle.Object AX r) (F : HolBundle.Object A s) where
  onOpen : ∀ q U, (dualPresentation E).Form U m q →ₗ[ℂ]
    (dualPresentation F).Form (pre f U) n q
  res : ∀ q ⦃V U⦄ (h : V ≤ U) t,
    onOpen q V ((dualPresentation E).restrictForm m q h t) =
      (dualPresentation F).restrictForm n q (BaseMap.mono f h) (onOpen q U t)
  comm : ∀ q U t, onOpen (q+1) U ((dualPresentation E).dbar U m q t) =
    (dualPresentation F).dbar (pre f U) n q (onOpen q U t)

variable {b c f} (P : FormMap f b c E F)

def FormMap.along :
    letI := b.charted
    letI := c.charted
    Diagram.Along f (diagramA (dualPresentation E) b m)
      (diagramA (dualPresentation F) c n) := by
  let := b.charted
  let := c.charted
  exact ⟨P.onOpen, P.res, P.comm⟩

variable (a : underlying (Serre.twist b M) ⟶ (push f).obj (underlying (Serre.twist c N)))

def FormMap.OnHolomorphic : Prop :=
  ∀ U t, P.onOpen 0 U (encodeTwist b e U t) =
    encodeTwist c u (pre f U) (a.hom.app (op U) t)

theorem FormMap.augments (h : P.OnHolomorphic e u a) :
    letI := b.charted
    letI := c.charted
    letI := b.real ∞
    letI := c.real ∞
    ResidueBoundaryLift.Augments P.along (identify b e) (identify c u) a := by
  let := b.charted
  let := c.charted
  let := b.real ∞
  let := c.real ∞
  intro U t
  exact (congrArg (P.onOpen 0 U) (encodeTwist_eq b e U t)).trans
    ((h U t).trans (encodeTwist_eq c u _ _).symm)

end
end KT3.DolbeaultExt

#print axioms KT3.DolbeaultExt.ordinary_ext
#print axioms KT3.DolbeaultExt.read_ext
#print axioms KT3.DolbeaultExt.encodeTwist_eq
#print axioms KT3.DolbeaultExt.FormMap.augments
