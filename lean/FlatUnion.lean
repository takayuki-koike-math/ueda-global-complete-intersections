import FlatLineExtension
import FlatExtension
import OpenCoefficient

/-! # A flat line on the union and its parallel frames on the prescribed patches -/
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

open KT3.FlatExtension
variable {J : Type} {W : J → Opens X} {U : J → Opens Y}
    {f : Y → X} (hf : A.Regular AX f) (h : ∀ j y, f y ∈ W j ↔ y ∈ U j)
    (cov : iSup U = ⊤)

abbrev atlas (AX : Atlas X) (W : J → Opens X) : Atlas (Domain W) := AX.openAtlas (iSup W)

theorem into (hf : A.Regular AX f) (h : ∀ j y, f y ∈ W j ↔ y ∈ U j) (cov : iSup U = ⊤) :
    A.Regular (atlas AX W) (along (Adjunction.base hf) h cov) := by
  intro y
  exact (Atlas.to_open_iff (iSup W) _).mpr (hf y)

abbrev OnUnion (hf : A.Regular AX f) (h : ∀ j y, f y ∈ W j ↔ y ∈ U j)
    (cov : iSup U = ⊤) (L : HolBundle.Object A 1) :=
  Extension (into hf h cov) L

theorem on_union (L : HolBundle.Object A 1) (hl : HasFlatStructure L)
    (r : X → Y) (hr : ContinuousOn r (↑(iSup W) : Set X)) (hid : ∀ y, r (f y) = y) :
    Nonempty (OnUnion hf h cov L) := by
  apply extend _ L hl (retract r hr)
  ext y
  exact hid y

variable {L : HolBundle.Object A 1}
    (D : OnUnion hf h cov L) (B : Parallel D.line (covers W))

theorem in_frames (ht : ∀ j, ContractibleSpace ↥(W j)) :
    Nonempty (Parallel D.line (covers W)) :=
  parallel D.line D.flat _ (trivializing W ht)

def coefficient (j : J) : D.line.data.HolSections (patches W j) ≃ AX.Ring (W j) :=
  (B.coefficient j).trans (OpenCoefficient.equiv AX (le_iSup W j))

theorem trace_character :
    sheafI A.object (Cech.classOf cov (FlatTrace.restrict (Adjunction.base hf) h (inflate W B.edge))
        (FlatTrace.closed _ h _ (closed_inflate W _ B.closed))) = Line.cl L := by
  have e := class_restrict (along (Adjunction.base hf) h cov) (W := patches W) h cov
    (covers W) B.edge B.closed
  refine (congrArg (sheafI A.object) e).trans ?_
  exact (pull_class (into hf h cov) D.line B.picard).symm.trans
    ((Line.eq_iff _ _).mpr D.identifies)

theorem trace_nonzero (hn : ¬ Isomorphic L (Line.trivial A)) :
    Cech.classOf cov (FlatTrace.restrict (Adjunction.base hf) h (inflate W B.edge))
        (FlatTrace.closed _ h _ (closed_inflate W _ B.closed)) ≠ 0 :=
  nonzero A _ L hn (trace_character hf h cov D B)

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.into
#print axioms KT3.FlatPicard.on_union
#print axioms KT3.FlatPicard.in_frames
#print axioms KT3.FlatPicard.coefficient
#print axioms KT3.FlatPicard.trace_character
#print axioms KT3.FlatPicard.trace_nonzero
