import DolbeaultExt

/-! # The canonical representative has its specified class in Ext. -/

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
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n r s : ℕ}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {M : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E : HolBundle.Object AX r} {F : HolBundle.Object A s}
    (b : AX.Pure m) (c : A.Pure n) (e : M ≅ E.sheaf) (u : N ≅ F.sheaf)

theorem project_apply (q : ℕ) (z : Cocycles E m q) :
    project e b q z =
      Serre.comparison b (E := Dual.bundle E.data) (F := Tangent.valued b m (Dual.bundle E.data))
        (Tangent.omegaEncoding b m (Dual.bundle E.data)) (Serre.twistSheaf b e) q
        (classOf (((Dual.bundle E.data).data).dbar ⊤ m)
          (fun _ t => ((Dual.bundle E.data).data).dbar_square t) q z) := rfl

/-- Passing a representative through project, forgetting modules, and reading
the Ext class on the Dolbeault resolution recovers its original cocycle class. -/
theorem project_ext (q : ℕ) (z : Cocycles E m q) :
    letI := b.charted
    letI := b.real ∞
    Realized.extComparison (diagramA ((Dual.bundle E.data).data) b m)
      (primitivesA ((Dual.bundle E.data).data) b m) (modelIso (E := Dual.bundle E.data)
      (G := Tangent.valued b m (Dual.bundle E.data)) b (Tangent.omegaEncoding b m (Dual.bundle E.data))
      (Serre.twistSheaf b e)) q
      (Underlying.compare (Serre.twist b M) q (project e b q z)) =
    classOf (((Dual.bundle E.data).data).dbar ⊤ m)
      (fun _ t => ((Dual.bundle E.data).data).dbar_square t) q z := by
  let := b.charted
  let := b.real ∞
  let g := Realized.extComparison (diagramA ((Dual.bundle E.data).data) b m)
    (primitivesA ((Dual.bundle E.data).data) b m) (modelIso (E := Dual.bundle E.data)
      (G := Tangent.valued b m (Dual.bundle E.data)) b (Tangent.omegaEncoding b m (Dual.bundle E.data))
      (Serre.twistSheaf b e)) q
  refine (congrArg g (congrArg (Underlying.compare (Serre.twist b M) q)
    (project_apply b e q z))).trans ?_
  have h := read_ext (p := m) (E := Dual.bundle E.data) (G := Tangent.valued b m (Dual.bundle E.data))
    (M := Serre.twist b M) b (Tangent.omegaEncoding b m (Dual.bundle E.data))
    (Serre.twistSheaf b e) q (classOf (((Dual.bundle E.data).data).dbar ⊤ m)
      (fun _ t => ((Dual.bundle E.data).data).dbar_square t) q z)
  exact h

end
end KT3.DolbeaultExt

#print axioms KT3.DolbeaultExt.project_apply
#print axioms KT3.DolbeaultExt.project_ext
