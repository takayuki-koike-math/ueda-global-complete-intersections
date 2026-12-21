import CIFrames
import CILineRigidity
import ANNS.ChapterIII.FiberCompactCover

/-! # Unitary frames on an ambient neighborhood of a closed subspace -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {a b c p : Y} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}


/-- Unitary flatness on an unspecified neighborhood, expressed using
actual frames of the given module. The union of these opens contains Y. -/
def FlatNear (i : A.object ⟶ AX.object) (M : Modules.Mod AX.object.space.toRingedSpace) : Prop :=
  ∃ (G : Y → Opens X) (f : ∀ y, Frame M (G y)), (∀ y, i.val.base y ∈ G y) ∧
    ∀ p q (x : X), x ∈ G p → x ∈ G q → ‖ratio (f p) (f q) x‖ = 1

namespace LineAtlas.Reframe

def ParallelX (E : D.Reframe) : Prop :=
  ∀ a b (x : X), x ∈ E.G a → x ∈ E.G b → ‖E.atlas.factor a b x‖ = 1

theorem factor_const {E : D.Reframe} (h : E.ParallelX)
    (ha : x ∈ E.G a) (hb : x ∈ E.G b) :
    ∀ᶠ z in 𝓝 x, E.atlas.factor a b z = E.atlas.factor a b x := by
  apply HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness.near_constant
    (E.atlas.factor_good ha hb)
  filter_upwards [(E.G a ⊓ E.G b).isOpen.eventually_mem
    (show x ∈ E.G a ⊓ E.G b from ⟨ha,hb⟩)] with z hz
  exact h a b z hz.1 hz.2

theorem parallel_iff (D : LineAtlas i r) :
    FlatNear i D.M ↔ ∃ E : D.Reframe, E.ParallelX := by
  constructor
  · rintro ⟨G,f,center,hu⟩
    exact ⟨⟨G,f,center,fun a b _ => hu a b _⟩,hu⟩
  rintro ⟨E,h⟩
  exact ⟨E.G,E.frame,E.center,h⟩

variable (E : D.Reframe)

theorem near_change (h : E.ParallelX) (ha : i.val.base p ∈ D.G a)
    (hb : i.val.base p ∈ E.G b) (hc : i.val.base p ∈ E.G c) :
    ∀ᶠ x in 𝓝 (i.val.base p),
      E.phase a b p • E.atlas.w b x = E.phase a c p • E.atlas.w c x := by
  filter_upwards [(E.G b ⊓ E.G c).isOpen.eventually_mem
    (show i.val.base p ∈ E.G b ⊓ E.G c from ⟨hb,hc⟩),factor_const h hb hc] with x hx he
  change E.atlas.factor b c x = E.atlas.t b c p at he
  rw [E.atlas.change hx.1 hx.2,he,smul_smul,E.phase_mul ha hb hc]

end LineAtlas.Reframe

end
end KT3.CI
#print axioms KT3.CI.LineAtlas.Reframe.factor_const
#print axioms KT3.CI.LineAtlas.Reframe.parallel_iff
#print axioms KT3.CI.LineAtlas.Reframe.near_change
