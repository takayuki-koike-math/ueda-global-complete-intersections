import ANNS.ChapterII.LocalDRPullExt
import ANNS.ChapterIII.PicardDolbeault

/-! # Naturality of scalar Dolbeault comparison along a map of resolutions

The hypotheses concern forms on open sets, in particular degree-zero
sections of the two structure sheaves. No compatibility on cohomology
is part of the data.
-/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open LocalDeRham
open AnalyticGeometry.Picard (O)
open AnalyticGeometry.Picard.Torus (dol)
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.DolbeaultPull
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
  (f : Y ⟶ X)

abbrev line (AX : Atlas X) := ProductBundle.bundle AX 1

/-- A pullback of scalar (0,q)-forms as a map of complexes of presheaves. -/
structure Pull (AX : Atlas X) (A : Atlas Y) where
  onOpen : ∀ q U, (line AX).Form U 0 q →ₗ[ℂ] (line A).Form (pre f U) 0 q
  res : ∀ q ⦃V U⦄ (h : V ≤ U) s,
    onOpen q V ((line AX).restrictForm 0 q h s) =
      (line A).restrictForm 0 q (BaseMap.mono f h) (onOpen q U s)
  comm : ∀ q U s, onOpen (q+1) U ((line AX).dbar U 0 q s) =
    (line A).dbar (pre f U) 0 q (onOpen q U s)

variable {f} (P : Pull f AX A)
  [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
  (bx : AX.Pure n) (by' : A.Pure m)

def Pull.along :
    letI := bx.charted
    letI := by'.charted
    Diagram.Along f (diagramA (line AX) bx 0) (diagramA (line A) by' 0) := by
  let := bx.charted
  let := by'.charted
  exact ⟨P.onOpen, P.res, P.comm⟩

def scalarIso : additiveSheaf (line AX) bx 0 ≅ O AX.object :=
  (additiveIso bx (line AX).functionEncoding).symm ≪≫
    (SheafOfModules.toSheaf _).mapIso (ProductBundle.lineIso AX)

/-- The scalar comparison on all degrees, using the trivial line. -/
def scalar (bx : AX.Pure n) (q : ℕ) : Dol (line AX) 0 q ≃+ Comparison.Hs (O AX.object) q :=
  (ordinaryA (line AX) bx 0 q).symm.toAddEquiv.trans
    (Underlying.via (coeff (line AX) bx 0) (scalarIso bx) q)

set_option maxHeartbeats 800000 in
/-- Agreement with the ANNS normalization of H¹(O). -/
theorem scalar_one (z : Dol (line AX) 0 1) : scalar bx 1 z = dol bx z := by
  let a := (additiveIso bx (line AX).functionEncoding).inv
  let l := (ProductBundle.lineIso AX).hom
  let v := (ordinaryA (line AX) bx 0 1).symm z
  let t := Underlying.compare (coeff (line AX) bx 0) 1 v
  let y := (Underlying.compare (line AX).sheaf 1).symm (Sheaf.H.map a 1 t)
  change Sheaf.H.map (a ≫ (Underlying.forgetAb _).map l) 1 t =
    Underlying.compare _ 1 ((Underlying.D _ 1).map l y)
  rw [Underlying.compare_natural, ← BaseMap.map_compose]
  exact congrArg (Sheaf.H.map _ 1)
    ((Underlying.compare (line AX).sheaf 1).apply_symm_apply _).symm

open scoped ContDiff
/-- The (0,0)-form attached to a holomorphic function. -/
def encodeFunction (U : Opens X) (s : (O AX.object).obj.obj (op U)) :
    (line AX).Form U 0 0 :=
  (line AX).functionEncoding.toForm U
    ((line AX).fromSheaf U ((ProductBundle.lineIso AX).inv.val.app (op U) s))

theorem encodeFunction_eq (U : Opens X) (s : (O AX.object).obj.obj (op U)) :
    letI := bx.charted
    letI := bx.real ∞
    (diagramA (line AX) bx 0).value (U := U) ((scalarIso bx).inv.hom.app (op U) s) =
      encodeFunction (AX := AX) U s := by
  let := bx.charted
  let := bx.real ∞
  exact read_encode bx (line AX).functionEncoding U
    ((line AX).fromSheaf U ((ProductBundle.lineIso AX).inv.val.app (op U) s))

variable (t : O AX.object ⟶ (push f).obj (O A.object))
def Pull.OnFunctions : Prop :=
  ∀ (U : Opens X) (s : (O AX.object).obj.obj (op U)),
    P.onOpen 0 U (encodeFunction (AX := AX) U s) =
       encodeFunction (AX := A) (pre f U) (t.hom.app (op U) s)

open ANNS.NonnegativeCohomology
def Pull.induced (q : ℕ) : Dol (line AX) 0 q →ₗ[ℂ] Dol (line A) 0 q :=
  cohomologyMap ((line AX).dbar ⊤ 0) (fun _ z ↦ (line AX).dbar_square z)
    ((line A).dbar ⊤ 0) (fun _ z ↦ (line A).dbar_square z)
    (fun q ↦ P.onOpen q ⊤) (fun q ↦ P.comm q ⊤) q

omit [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y] in
private theorem square (f : Y ⟶ X)
    {L M : AbSheaf X} {N R : AbSheaf Y} (e : L ≅ M) (u : N ≅ R)
    (a : M ⟶ (push f).obj R) (b : L ⟶ (push f).obj N)
    (h : a ≫ (push f).map u.inv = e.inv ≫ b) :
    e.hom ≫ a = b ≫ (push f).map u.hom := by
  rw [← cancel_mono ((push f).map u.inv), Category.assoc, h, e.hom_inv_id_assoc,
    Category.assoc, ← (push f).map_comp, u.hom_inv_id, (push f).map_id, Category.comp_id]

section
open scoped Manifold
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {D : Diagram E X} {B : Diagram F Y} {M : AbSheaf X} {N : AbSheaf Y}

private theorem viaForms (φ : Diagram.Along f D B) (e : D.flat ≅ M) (u : B.flat ≅ N)
    (a : M ⟶ (push f).obj N)
    (h : ∀ (U : Opens X) (s : M.obj.obj (op U)),
      φ.onOpen 0 U (D.value (U := U) (e.inv.hom.app (op U) s)) =
      B.value (U := pre f U) (u.inv.hom.app _ (a.hom.app (op U) s)))
    (p : D.Primitives) (r : B.Primitives) (q : ℕ) (z : D.Cohomology q) :
    pullSheaf f a q ((Realized.extComparison D p e q).symm z) =
      (Realized.extComparison B r u q).symm (φ.induced q z) := by
  have hs : a ≫ (push f).map u.inv = e.inv ≫ φ.coefficient := by
    ext U s
    apply B.value_injective (pre f U.unop)
    exact (h U.unop s).symm.trans (φ.onFlat_value U.unop (e.inv.hom.app U s)).symm
  have ht := square f e u a φ.coefficient hs
  apply (Realized.extComparison B r u q).eq_symm_apply.mpr
  exact (φ.ext_natural e u a ht p r q ((Realized.extComparison D p e q).symm z)).trans
    (congrArg (φ.induced q) ((Realized.extComparison D p e q).apply_symm_apply z))
end
/-- Naturality for every degree of the scalar Dolbeault resolution. -/
theorem natural (h : P.OnFunctions t) (q : ℕ) (z : Dol (line AX) 0 q) :
    pullSheaf f t q (scalar bx q z) = scalar by' q (P.induced q z) := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let := by'.real ∞
  let D := diagramA (line AX) bx 0
  let B := diagramA (line A) by' 0
  let φ := P.along bx by'
  let e : D.flat ≅ O AX.object := scalarIso bx
  let u : B.flat ≅ O A.object := scalarIso by'
  have h0 (U : Opens X) (s : (O AX.object).obj.obj (op U)) :
      φ.onOpen 0 U (D.value (U := U) (e.inv.hom.app (op U) s)) =
      B.value (U := pre f U) (u.inv.hom.app _ (t.hom.app (op U) s)) :=
    (congrArg (P.onOpen 0 U) (encodeFunction_eq bx U s)).trans
       ((h U s).trans (encodeFunction_eq by' _ _).symm)
  exact viaForms (D := D) (B := B) (M := O AX.object) (N := O A.object)
    φ e u t h0 (primitivesA (line AX) bx 0) (primitivesA (line A) by' 0) q z

theorem natural_one (h : P.OnFunctions t) (z : Dol (line AX) 0 1) :
    pullSheaf f t 1 (dol bx z) = dol by' (P.induced 1 z) := by
  exact (congrArg (pullSheaf f t 1) (scalar_one bx z).symm).trans
    ((natural P bx by' t h 1 z).trans (scalar_one by' (P.induced 1 z)))
end
end KT3.DolbeaultPull

#print axioms KT3.DolbeaultPull.natural
#print axioms KT3.DolbeaultPull.natural_one