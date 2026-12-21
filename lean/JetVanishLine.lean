import JetVanish
import FlatCharacters

/-! # Holomorphic non-torsion and nonvanishing of all the coefficient characters -/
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

variable {Y : TopCat.{0}} {A : Atlas Y} {J : Type} {U : J → Opens Y}

/-- No positive tensor power is holomorphically trivial. -/
def Nontorsion (L : HolBundle.Object A 1) : Prop :=
  ∀ m : ℕ, 0 < m → ¬ Isomorphic (Line.power L m) (Line.trivial A)

variable (L : HolBundle.Object A 1) (cov : iSup U = ⊤)
    (N : Edges U Torus) (cl : Cech.Closed N)
    (hz : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)

include hz in
theorem negative_of_nontorsion (h : Nontorsion L) (m : ℕ) (hm : 0 < m) :
    Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0 := by
  rw [negative_class cov cl m,neg_ne_zero]
  apply nonzero A (m • Cech.classOf cov N cl) (Line.power L m) (h m hm)
  rw [Line.power_class,← hz,map_nsmul]
  rfl

include hz in
theorem nontorsion_iff [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] :
    Nontorsion L ↔
      ∀ m, 0 < m → Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0 := by
  refine ⟨negative_of_nontorsion L cov N cl hz,?_⟩
  intro h m hm ht
  apply h m hm
  rw [negative_class cov cl m,neg_eq_zero]
  apply injective A
  have ht' := ((Line.eq_iff _ _).mpr ht).trans (Line.zero A)
  rw [Line.power_class,← hz] at ht'
  rw [map_nsmul,map_zero]
  exact ht'

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.negative_of_nontorsion
#print axioms KT3.FlatPicard.nontorsion_iff
