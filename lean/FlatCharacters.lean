import ANNS.ChapterIII.UnitaryLineClasses
import ANNS.ChapterIII.UedaFlatFrames

/-! # Holomorphic line representatives of the unitary character group -/
open CategoryTheory TopologicalSpace Opposite
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle AnalyticGeometry
open Potentials.FlatLines OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.FlatPicard
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}

variable (B : Atlas X) (u : Cech.Class X Torus)

def realize : HolBundle.Object B 1 :=
  Quotient.out (s := HolBundle.isomorphisms B 1) ((Line.picard B).symm (sheafI B.object u))

theorem realize_class : Line.cl (realize B u) = sheafI B.object u := by
  rw [← Line.picard_apply]
  have he : bundleClass (realize B u) = (Line.picard B).symm (sheafI B.object u) :=
    Quotient.out_eq _
  rw [he,Equiv.apply_symm_apply]

theorem realize_flat : HasFlatStructure (realize B u) :=
  (sheaf_image_iff (R := B.object) (realize B u).rank).mp ⟨u,(realize_class B u).symm⟩

theorem character (L : HolBundle.Object B 1) (h : HasFlatStructure L) :
    ∃ v : Cech.Class X Torus, sheafI B.object v = Line.cl L :=
  (sheaf_image_iff (R := B.object) L.rank).mpr h

theorem nonzero (L : HolBundle.Object B 1) (hn : ¬ Isomorphic L (Line.trivial B))
    (he : sheafI B.object u = Line.cl L) : u ≠ 0 := by
  rintro rfl
  apply hn
  exact (Line.eq_iff _ _).mp (he.symm.trans ((map_zero _).trans (Line.zero B).symm))

theorem injective [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    Function.Injective (sheafI B.object) := by
  let : CompactSpace B.object.space := (inferInstance : CompactSpace X)
  exact sheaf_injective (example_2_31_i B.manifold)

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.realize_class
#print axioms KT3.FlatPicard.realize_flat
#print axioms KT3.FlatPicard.character
#print axioms KT3.FlatPicard.nonzero
#print axioms KT3.FlatPicard.injective
