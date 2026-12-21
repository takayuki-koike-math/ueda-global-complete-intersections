import FlatCharacters
import ANNS.ChapterIII.FiberTwistDescent
import ANNS.ChapterIII.HolomorphicSectionSpace

/-! # Parallel frames on a given holomorphic line with a prescribed unitary class -/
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

open Descent Descent.Frame FiberExpansion
variable {J : Type} {U : J → Opens X}
    (L : HolBundle.Object AX 1) (hu : iSup U = ⊤) {a : Edges U Torus}
    (ha : Cech.Closed a) (e : sheafI AX.object (Cech.classOf hu a ha) = Line.cl L)

def equivSheaf (e : sheafI AX.object (Cech.classOf hu a ha) = Line.cl L) :
    L.sheaf ≅ Twist.sheaf AX hu ha :=
  Classical.choice ((class_eq_iff L.rank (Twist.invertible AX hu ha)).mp
    (e.symm.trans (Twist.picard AX hu ha).symm))

def frames (e : sheafI AX.object (Cech.classOf hu a ha) = Line.cl L) (j : J) :
    Descent.Frame L.sheaf (U j) :=
  ((Twist.glue AX hu ha).framed.transport (equivSheaf L hu ha e)).frame j

theorem presents (e : sheafI AX.object (Cech.classOf hu a ha) = Line.cl L) :
    UedaEstimate.Bundle.Presents (R := AX.object) (frames L hu ha e) hu a := by
  let c := (Twist.glue AX hu ha).framed
  refine Eq.trans (show cm U (Potentials.FlatLines.inclusion AX.object) 1 a = c.a from
    Twist.presented AX hu ha) ?_
  funext t
  exact (congrArg Additive.ofMul (Units.ext (c.transport_coeff (equivSheaf L hu ha e)
    (t 0) (t 1) (T := meet U t) (fun _ hx => hx 0) (fun _ hx => hx 1)))).symm

theorem factor (e : sheafI AX.object (Cech.classOf hu a ha) = Line.cl L)
    (j k : J) (x : ↥(U j ⊓ U k)) :
    AX.object.value x (coeff (frames L hu ha e j) (frames L hu ha e k)
      inf_le_left inf_le_right) = transition a j k x.val :=
  UedaEstimate.Bundle.presentation_value (R := AX.object) _ hu (presents L hu ha e) j k x

/-- Every holomorphic section has a unique holomorphic coefficient in this frame. -/
def localCoefficient (e : sheafI AX.object (Cech.classOf hu a ha) = Line.cl L) (j : J) :
    L.data.HolSections (U j) ≃ AX.Ring (U j) :=
  (L.data.fromSheaf (U j)).symm.toEquiv.trans
    ⟨val (frames L hu ha e j) le_rfl,vec (frames L hu ha e j) le_rfl,
      fun u => vec_val (frames L hu ha e j) le_rfl u,
      fun u => val_vec (frames L hu ha e j) le_rfl u⟩

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.equivSheaf
#print axioms KT3.FlatPicard.presents
#print axioms KT3.FlatPicard.factor
#print axioms KT3.FlatPicard.localCoefficient
