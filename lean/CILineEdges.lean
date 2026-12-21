import CILine
import VolumeFrame

/-! # The circle cocycle on any subordinate cover represents the restricted line -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r : ℕ}
    {a b c p : Y} {x : X} {V : Opens X}
open AnalyticGeometry.Cartier.Pullback

open OrderedCech OrderedCech.Comparison UedaEstimate UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext

namespace LineAtlas
variable (D : LineAtlas i r) {J : Type} {U : J → Opens Y} (g : J → Y)
    (sub : ∀ j p, p ∈ U j → i.val.base p ∈ D.G (g j))

include sub in
theorem parallel : PhaseEdge.Parallel U (fun j k => D.t (g j) (g k)) := by
  intro j k
  refine ⟨?_,fun y => D.unit _ _ _ (sub j _ y.property.1) (sub k _ y.property.2)⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  exact continuous_subtypeVal.continuousAt.eventually
    (D.t_const (sub j _ y.property.1) (sub k _ y.property.2))

def edges : Edges U Torus := PhaseEdge.edges U _ (D.parallel g sub)

theorem read {j k : J} (hj : p ∈ U j) (hk : p ∈ U k) :
    Cech.transition (D.edges g sub) j k p = D.t (g j) (g k) p :=
  PhaseEdge.read U _ (D.parallel g sub) hj hk

def onBase (j : J) : Frame (FlatIdeal.pull i D.M) (U j) :=
  ResidueStalks.VolumeFrame.shrink (FlatIdeal.along i (D.frame (g j)))
    (show U j ≤ FlatIdeal.pre i (D.G (g j)) from fun _ h => sub j _ h)

variable (cov : iSup U = ⊤)

theorem presents :
    UedaEstimate.Bundle.Presents (R := A.object) (D.onBase g sub) cov (D.edges g sub) := by
  apply LinePull.presents_of_coeff
  intro f z
  rw [D.read g sub (z.property 0) (z.property 1)]
  exact LinePull.restricted_coeff (O := fun y => FlatIdeal.pre i (D.G y))
    i D.frame (fun _ _ => Iff.rfl) (g (f 0)) (g (f 1)) (meet U f)
    (fun _ h => sub _ _ (h 0)) (fun _ h => sub _ _ (h 1)) z

include cov in
theorem closed : Cech.Closed (D.edges g sub) := (D.presents g sub cov).closed

theorem cls :
    sheafI A.object (Cech.classOf cov (D.edges g sub) (D.closed g sub cov)) =
      Intersection.restrictLine i (lineClass D.M D.inv) :=
  (UedaEstimate.Bundle.presentation_picard (R := A.object) (D.onBase g sub) cov
    (D.presents g sub cov) (FramePullback.invertible (ringed i) D.inv)).trans
      (Intersection.restrict_apply i D.inv).symm

end LineAtlas
end
end KT3.CI
#print axioms KT3.CI.LineAtlas.parallel
#print axioms KT3.CI.LineAtlas.read
#print axioms KT3.CI.LineAtlas.presents
#print axioms KT3.CI.LineAtlas.closed
#print axioms KT3.CI.LineAtlas.cls
