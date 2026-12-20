import PushResolution
import ANNS.ChapterII.LocalDRRealConnecting

/-! # The Ext boundary of a lifted representative

The exact row is the row of coefficient sheaves. Its resolutions need only
form a complex of augmented complexes. In particular we can take the third
complex on the closed subspace, with no claim of termwise exactness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.BaseMap
open LocalDeRham LocalDeRham.Realized HomologicalComplex ResolutionCycles
open SheafModules SheafModules.AbelianSupports ANNS.NonnegativeCohomology

namespace KT3.ResidueBoundaryLift

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096

attribute [local instance] has_ext enough BaseMap.additive BaseMap.left BaseMap.right
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

attribute [local instance] ClosedPush.additive
open scoped ContDiff Manifold

variable {E F : Type} {X Y : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    {D B : Diagram E X} {R : Diagram F Y} {f : Y ⟶ X}

/-- The square in degree zero only needs to be checked on sections. -/
def Augments {L : AbSheaf X} {N : AbSheaf Y} (Q : Diagram.Along f B R)
    (e : B.flat ≅ L) (u : R.flat ≅ N) (a : L ⟶ (push f).obj N) : Prop :=
  ∀ (U : Opens X) (s : L.obj.obj (op U)),
    Q.onOpen 0 U (B.value (U := U) (e.inv.hom.app (op U) s)) =
    R.value (U := pre f U) (u.inv.hom.app _ (a.hom.app (op U) s))

theorem Augments.square {L : AbSheaf X} {N : AbSheaf Y} {Q : Diagram.Along f B R}
    {e : B.flat ≅ L} {u : R.flat ≅ N} {a : L ⟶ (push f).obj N}
    (h : Augments Q e u a) :
    (e.inv ≫ B.aug) ≫ Q.term 0 = a ≫ (push f).map (u.inv ≫ R.aug) := by
  ext U s
  exact h U.unop s

variable (P : Diagram.Along (𝟙 X) D B) (Q : Diagram.Along f B R)

/-- The map to the direct image complex. -/
def directChain : B.abComplex ⟶ applied (push f) R.abComplex where
  f := Q.term
  comm' := by
    intro i j hij
    obtain rfl : i+1 = j := hij
    exact (Q.term_d i).symm

def inclusion : D.abComplex ⟶ B.abComplex where
  f := P.term
  comm' := by
    intro i j hij
    obtain rfl : i+1 = j := hij
    exact (P.term_d i).symm

def Vanishes : Prop := ∀ n U s, Q.onOpen n U (P.onOpen n U s) = 0

theorem compose_zero (h0 : Vanishes P Q) : inclusion P ≫ directChain Q = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  ext U s
  exact h0 n U.unop s

variable {M L : AbSheaf X} {N : AbSheaf Y} {ι : M ⟶ L}
    {r : L ⟶ (push f).obj N} {hz : ι ≫ r = 0}
    (hS : (ShortComplex.mk ι r hz).ShortExact) (hf : Topology.IsClosedEmbedding f)
    (e : D.flat ≅ M) (t : B.flat ≅ L) (u : R.flat ≅ N)
    (hι : Augments (f := 𝟙 X) P e t ι) (hr : Augments Q t u r) (h0 : Vanishes P Q)
    (p : D.Primitives) (s : B.Primitives) (v : R.Primitives)

include hf hι hr h0 s in
/-- If b lifts θ and db is the image of w, the class of w is precisely
the connecting class, with the ANNS normalization of the Ext boundary. -/
theorem compared_lift (q : ℕ) (θ : ANNS.NonnegativeCohomology.cycles R.δ q)
    (b : (B.P q).obj ⊤) (hb : Q.onOpen q ⊤ b = θ.val)
    (w : ANNS.NonnegativeCohomology.cycles D.δ (q+1))
    (hw : P.onOpen (q+1) ⊤ w.val = B.δ q b)
    (x : Comparison.Hs ((push f).obj N) q)
    (hx : extComparison R v u q (pullSheaf f (G := N) (𝟙 _) q x) =
      classOf R.δ R.sq q θ) :
    extComparison D p e (q+1) (connectingS hS q x) =
      classOf D.δ D.sq (q+1) w := by
  let g := (toExt X q).app ((push f).obj N)
  obtain ⟨z,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective g.hom).mp inferInstance).2 x
  change extComparison _ _ _ _ (pullSheaf f (G := N) (𝟙 _) q
    ((toExt X q).hom.app _ z)) = _ at hx
  rw [← pull_ext, ext_reindex, ClosedPush.comparison_pull f hf] at hx
  have heq := AbelianSupports.ext_boundary hS q z
  refine (congrArg (extComparison D p e (q+1)) heq.symm).trans ?_
  refine (ext_reindex D p e (q+1) (derivedBoundary (allSections X) hS q z)).trans ?_
  let K := ShortComplex.mk _ _ (compose_zero P Q h0)
  let a : ShortComplex.mk ι r hz ⟶ (ResolutionRow.columns K).X 0 :=
    ShortComplex.homMk (e.inv ≫ D.aug) (t.inv ≫ B.aug) ((push f).map (u.inv ≫ R.aug))
      hι.square hr.square
  refine Realized.compared_lift (K := K) (T := allSections X) hS a
    (Realized.reindex (ordinaryResolution D p) e)
    (Realized.reindex (ordinaryResolution B s) t)
    (ClosedPush.resolution f hf (Realized.reindex (ordinaryResolution R v) u))
    D.sq (ordinaryModel D) B.sq (ordinaryModel B) R.sq
    (ClosedPush.model f R.sq (ordinaryModel R)) q θ b ?_ w ?_ z hx
  · exact congrArg ((ordinaryModel R).hom.f q) hb
  · exact congrArg ((ordinaryModel B).hom.f (q+1)) hw

end KT3.ResidueBoundaryLift

#print axioms KT3.ResidueBoundaryLift.Augments.square
#print axioms KT3.ResidueBoundaryLift.compose_zero
#print axioms KT3.ResidueBoundaryLift.compared_lift
