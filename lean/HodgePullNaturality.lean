module

public import ANNS.ChapterIII.SurfaceHodgeNumbers
public import ANNS.ChapterIII.PicardRealEquivalence
public import ANNS.ChapterIII.DolbeaultHodgeSymmetry
public import ANNS.ChapterII.LocalDRPullExt
public import ANNS.ChapterIII.PicardDolbeault

/-! # Naturality of scalar Dolbeault comparison along a map of resolutions

The hypotheses concern forms on open sets, in particular degree-zero
sections of the two structure sheaves. No compatibility on cohomology
is part of the data.
-/

@[expose] public section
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

namespace ANNS.ChapterIII.DolbeaultPull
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

set_option maxHeartbeats 1500000 in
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
end ANNS.ChapterIII.DolbeaultPull

#print axioms ANNS.ChapterIII.DolbeaultPull.natural
#print axioms ANNS.ChapterIII.DolbeaultPull.natural_one


open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault Hodge
open ANNS.NonnegativeCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 220000

namespace ANNS.ChapterIII.KahlerConjugation
noncomputable section

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {n m : ℕ} {AX : Atlas X} {A : Atlas Y} {bx : AX.Pure n} {by' : A.Pure m}

abbrev HolOne {Z : Type} [TopologicalSpace Z] {A : Atlas Z} {k : ℕ} (b : A.Pure k) := (Tangent.cotangent b).data.HolSections ⊤
abbrev Forms {Z : Type} [TopologicalSpace Z] (A : Atlas Z) := ProductBundle.bundle A 1
abbrev metric {Z : Type} [TopologicalSpace Z] (A : Atlas Z) := (IsUnitaryFlat.trivial A 1).metric

/-- Hodge conjugation is taken on the actual holomorphic cotangent sections. -/
def conjugate {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {A : Atlas Z} {k : ℕ} {b : A.Pure k} (g : Fundamental.Metric b) (hg : g.Kahler) : HolOne b ≃ₗ⋆[ℂ] Comparison.Hs (O A.object) 1 :=
  ((DeRham.oneFormSections b).symm.trans (DeRham.scalarSymmetry g hg 1 0)).trans (dol b)


def cycle {Z : Type} [TopologicalSpace Z] {AX : Atlas Z} {k : ℕ} (b : AX.Pure k) (u : HolOne b) : cycles ((Forms AX).dbar ⊤ 1) 0 :=
  zeroEquiv ((Forms AX).dbar ⊤ 1) (fun _ w => (Forms AX).dbar_square w)
    ((Hodge.DeRham.oneFormSections b).symm u)

/-- Conjugation of the actual scalar form. No Kähler metric is used here. -/
def antiForm (bx : AX.Pure n) (u : HolOne bx) : (Forms AX).Form ⊤ 0 1 :=
  (IsUnitaryFlat.scalarPartners AX).metricDual (metric AX) (cycle bx u).val

variable (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

/-- A closed representative of the conjugate class. -/
def antiCycle (u : HolOne bx) : cycles ((Forms AX).dbar ⊤ 0) 1 :=
  let w := (harmonicIso gx (metric AX) 1 0).symm ((DeRham.oneFormSections bx).symm u)
  let v := conjugateScalar gx hx 1 0 w
  ⟨v.val, harmonic_closed gx (metric AX) 0 1 v⟩

theorem antiCycle_val (u : HolOne bx) : (antiCycle gx hx u).val = antiForm bx u := by
  let t := (DeRham.oneFormSections bx).symm u
  let w := (harmonicIso gx (metric AX) 1 0).symm t
  have hw : w.val = (cycle bx u).val :=
    congrArg (fun z ↦ (zeroEquiv ((Forms AX).dbar ⊤ 1)
      (fun _ v ↦ (Forms AX).dbar_square v) z).val)
      ((harmonicIso gx (metric AX) 1 0).apply_symm_apply t)
  exact congrArg (fun v ↦ (IsUnitaryFlat.scalarPartners AX).metricDual (metric AX) v) hw

theorem conjugate_class (u : HolOne bx) :
    conjugate gx hx u = dol bx
      (classOf ((Forms AX).dbar ⊤ 0) (fun _ v ↦ (Forms AX).dbar_square v) 1 (antiCycle gx hx u)) :=
  rfl


variable (f : Y ⟶ X) (t : O AX.object ⟶ (push f).obj (O A.object)) (res : HolOne bx →ₗ[ℂ] HolOne by')
  (P : DolbeaultPull.Pull f AX A)

/-- Naturality only requires the pullback rule on actual forms and functions. -/
theorem compat (zero : P.OnFunctions t)
    (one : ∀ u, P.onOpen 1 ⊤ (antiForm bx u) = antiForm by' (res u)) (u : HolOne bx) :
    pullSheaf f t 1 (conjugate gx hx u) = conjugate gy hy (res u) := by
  rw [conjugate_class, conjugate_class]
  refine (DolbeaultPull.natural_one P bx by' t zero _).trans ?_
  apply congrArg (dol by')
  rw [DolbeaultPull.Pull.induced, cohomologyMap_classOf]
  apply congrArg (ANNS.NonnegativeCohomology.classOf _ _ 1)
  apply Subtype.ext
  change P.onOpen 1 ⊤ (antiCycle gx hx u).val = (antiCycle gy hy (res u)).val
  rw [antiCycle_val, antiCycle_val, one]

end
end ANNS.ChapterIII.KahlerConjugation

#print axioms ANNS.ChapterIII.KahlerConjugation.antiCycle_val
#print axioms ANNS.ChapterIII.KahlerConjugation.conjugate_class
#print axioms ANNS.ChapterIII.KahlerConjugation.compat
