import ExactPoleClass
import DolbeaultBoundary
import DolbeaultMapCycle

/-! # Realizing the connecting map by actual forms

Start with any representative of the boundary. Its image in the pole
complex is exact. Subtracting the residue class of a primitive leaves a
class with zero boundary, hence the residue of a closed pole form.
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

abbrev Sequence.traceClass (q : ℕ) :=
  (ImageComparison.equivalence hi (Serre.twist c N) q).toLinearMap.comp
    (ResidueCohomology.induced p q)

abbrev Sequence.delta (q : ℕ) :=
  (ResidueCohomology.boundary hs q).comp
    (ImageComparison.equivalence hi (Serre.twist c N) q).symm.toLinearMap

omit [CompactSpace Y] [T2Space Y] in
theorem Sequence.primitive_of_class (q : ℕ) (y : Serre.Group A (Serre.twist c N) q)
    (w : Cocycles E m (q+1)) (hw : project e b (q+1) w = Sequence.delta hi hs q y)
    (he : project t b (q+1) (R.incl.mapCycle (q+1) w) =
      ResidueCohomology.induced ι (q+1) (project e b (q+1) w)) :
    ∃ a : (dualPresentation T).Form ⊤ m q,
      R.incl.onOpen (q+1) ⊤ w.val = (dualPresentation T).dbar ⊤ m q a := by
  apply primitive_of_zero t b q (R.incl.mapCycle (q+1) w)
  rw [he,hw]
  exact ResidueCohomology.induced_boundary hs q
    ((ImageComparison.equivalence hi (Serre.twist c N) q).symm y)

theorem Sequence.repair (q : ℕ) (y : Serre.Group A (Serre.twist c N) q)
    (w : Cocycles E m (q+1)) (hw : project e b (q+1) w = Sequence.delta hi hs q y)
    (a : (dualPresentation T).Form ⊤ m q)
    (ha : R.incl.onOpen (q+1) ⊤ w.val = (dualPresentation T).dbar ⊤ m q a)
    (hr : ∀ v : Cocycles T m q, project u c q (R.res.mapCycle q v) =
      Sequence.traceClass (p := p) hi q (project t b q v)) :
    ∃ (s : (dualPresentation T).Form ⊤ m q) (θ : Cocycles F n q),
      R.incl.onOpen (q+1) ⊤ w.val = (dualPresentation T).dbar ⊤ m q s ∧
      R.res.onOpen q ⊤ s = θ.val ∧ project u c q θ = y := by
  have hd : (dualPresentation F).dbar ⊤ n q (R.res.onOpen q ⊤ a) = 0 := by
    exact (R.res.comm q ⊤ a).symm.trans
      ((congrArg (R.res.onOpen (q+1) ⊤) ha.symm).trans (R.comp _ _ _))
  let θ₀ : Cocycles F n q := ⟨R.res.onOpen q ⊤ a,hd⟩
  have he : Sequence.delta hi hs q (project u c q θ₀) = project e b (q+1) w :=
    (R.boundary hi hs q θ₀ a rfl w ha).symm
  have hz : Sequence.delta hi hs q (y - project u c q θ₀) = 0 := by
    rw [map_sub,he,hw,sub_self]
  obtain ⟨v,hv⟩ := (ResidueCohomology.transported hs
    (ImageComparison.equivalence hi (Serre.twist c N) q) (y - project u c q θ₀)).mp hz
  obtain ⟨z,hz⟩ := onto t b q v
  refine ⟨a + z.val,θ₀ + R.res.mapCycle q z,?_,map_add _ _ _,?_⟩
  · have hh : (dualPresentation T).dbar ⊤ m q z.val = 0 := z.property
    rw [map_add,hh,add_zero,ha]
  · rw [map_add,hr,hz]
    exact (congrArg (project u c q θ₀ + ·) hv).trans (by abel)

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.Sequence.primitive_of_class
#print axioms KT3.DolbeaultExt.Sequence.repair
