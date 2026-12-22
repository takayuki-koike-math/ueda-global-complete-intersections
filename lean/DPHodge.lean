import KahlerOne

/-! # §5. Vanishing for the trivial line via holomorphic one-forms

Identify the sheaf of the trivial bundle with the structure sheaf.
Kähler Hodge symmetry then detects its first cohomology by holomorphic
cotangent sections in every dimension.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open AnalyticGeometry
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]
    {A : Atlas X} {n : ℕ} {b : A.Pure n}

theorem trivial_zero_iff (g : Fundamental.Metric b) (hg : g.Kahler) :
    Subsingleton (Serre.Group A (Line.trivial A).sheaf 1) ↔
      Subsingleton (KahlerOne.HolOne b) := by
  let p : Serre.Group A (Line.trivial A).sheaf 1 ≃ₗ[ℂ] StructureDual.H1 A :=
    (Serre.Group.change (A := A) 1 (ProductBundle.lineIso A)).trans (StructureDual.compare A)
  let e := p.toEquiv.trans (KahlerOne.conjugate g hg).symm.toEquiv
  exact ⟨fun h => ⟨fun _ _ => e.symm.injective (h.elim _ _)⟩,
    fun h => ⟨fun _ _ => e.injective (h.elim _ _)⟩⟩

end
end KT3.CI.DP
#print axioms KT3.CI.DP.trivial_zero_iff
