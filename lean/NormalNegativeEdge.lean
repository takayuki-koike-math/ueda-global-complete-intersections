import ANNS.ChapterIII.FiberUnitaryPowers
import ANNS.ChapterIII.UnitaryLineClasses
import ANNS.ChapterIII.LineBundleOperations
import ANNS.ChapterIII.UedaFlatFrames

/-! # Realizing negative powers of a unitary transition cocycle -/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle FiberExpansion
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.FlatPicard
noncomputable section

variable {Y : TopCat.{0}} {J : Type} {U : J → Opens Y}
    {A : Atlas Y} (cov : iSup U = ⊤) (N : Edges U Torus)

/-- The inverse tensor power uses the additive notation on the circle group. -/
def negative (N : Edges U Torus) (m : ℕ) : Edges U Torus := (-(m : ℤ)) • N

theorem negative_closed {N : Edges U Torus} (cl : Cech.Closed N) (m : ℕ) :
    Cech.Closed (negative N m) := closed_power cl (-(m : ℤ))

theorem negative_transition (m : ℕ) (j k : J) (y : Y) :
    transition (negative N m) j k y = (transition N j k y)⁻¹ ^ m := by
  rw [negative,transition_power,zpow_neg,zpow_natCast,inv_pow]

variable {N} (cl : Cech.Closed N)

theorem negative_class (m : ℕ) :
    Cech.classOf cov (negative N m) (negative_closed cl m) = -(m • Cech.classOf cov N cl) := by
  exact (class_power cov cl (-(m : ℤ))).trans (by rw [neg_smul,natCast_zsmul])

theorem negative_character (L : HolBundle.Object A 1)
    (h : sheafI A.object (Cech.classOf cov N cl) = Line.cl L) (m : ℕ) :
    sheafI A.object (Cech.classOf cov (negative N m) (negative_closed cl m)) =
      Line.cl (Line.dual (Line.power L m)) := by
  rw [Line.dual_class,Line.power_class,← h,negative_class cov cl,map_neg,map_nsmul]
  rfl

theorem negative_flat (L : HolBundle.Object A 1)
    (h : sheafI A.object (Cech.classOf cov N cl) = Line.cl L) (m : ℕ) :
    HasFlatStructure (Line.dual (Line.power L m)) :=
  (sheaf_image_iff (R := A.object) (Line.dual (Line.power L m)).rank).mp
    ⟨_,negative_character cov cl L h m⟩

theorem negative_exclusion {G : Type} [AddCommGroup G] (r : G →+ Cech.Class Y Torus)
    (h : ∀ m : ℕ, 0 < m → ∀ u, r u ≠ m • Cech.classOf cov N cl)
    {m : ℕ} (hm : 0 < m) (u : G) :
    r u ≠ Cech.classOf cov (negative N m) (negative_closed cl m) := by
  intro he
  apply h m hm (-u)
  rw [map_neg,he,negative_class,neg_neg]

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.negative_closed
#print axioms KT3.FlatPicard.negative_transition
#print axioms KT3.FlatPicard.negative_class
#print axioms KT3.FlatPicard.negative_character
#print axioms KT3.FlatPicard.negative_flat
#print axioms KT3.FlatPicard.negative_exclusion
