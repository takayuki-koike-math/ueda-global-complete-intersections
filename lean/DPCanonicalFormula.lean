import DPCanonicalGauge
import DPCanonicalPower

/-! # The canonical bundle formula for the blow-up of a point -/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open AnalyticGeometry AnalyticGeometry.Adjunction Atlas HolBundle HolBundle.Line
variable {X : TopCat.{0}} [T1Space X] {A : Atlas X} {p : X}
  {c : Center A p n} {b : A.Pure (n+1)}
  {L : HolBundle.Object c.atlas 1} {e : Exceptional c L}


theorem canonical_class (c : Center A p n) (b : A.Pure (n+1))
    {L : HolBundle.Object c.atlas 1} (e : Exceptional c L) :
    Line.cl (Tangent.canonical (c.pure b)) =
      Intersection.restrictLine c.morphism (Line.cl (Tangent.canonical b)) + n • (show Picard.Classes c.atlas.object from Line.cl L) := by
  let P : ∀ z, Patch b e z := fun z => Classical.choice (patch_exists b e z)
  let W : c.space → Opens c.space := fun z => (P z).W
  have cov : iSup W = ⊤ := top_unique fun z _ => Opens.mem_iSup.mpr ⟨z,(P z).mem⟩
  let K := Tangent.canonical b
  let r : ChangeIndex (Tangent.canonical (c.pure b)) W :=
    ⟨id, fun x _ hz => (P x).up hz⟩
  let t : ChangeIndex L W := ⟨fun x => (P x).i,fun x _ hz => (P x).line hz⟩
  let s : ChangeIndex (K.data.pullObject c.regular) W :=
    ⟨fun x => frameAt K (c.proj x) (c.proj x),fun x z hz =>
      ⟨by rw [← b.recenter]; exact (P x).down hz,(P x).down hz⟩⟩
  unfold Center.morphism
  rw [pull_class]
  refine power_rule (W:=W) (fun x => (P x).u)
    (fun x _ h => (P x).good h) (fun x _ h => (P x).unit h) _ _ _ cov r s t ?_
  intro x y z hx hy
  have hf : factor (K.data.pullObject c.regular) (s.index x) (s.index y) z =
      Adjunction.jac b (c.proj x) (c.proj y) (c.proj z) :=
    frame_entry K c.regular (c.proj x) (c.proj y) (c.proj x) (c.proj y) z
      (s.le x hx) (s.le y hy)
  rw [hf]
  exact gauge (P x) (P y) hx hy

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.canonical_class
