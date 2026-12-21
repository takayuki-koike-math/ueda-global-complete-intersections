import CILineMixed
import CILineMaximum

/-! # Changing the system of flat frames on a compact connected base

Two systems need not carry the same length normalization. Their cross
ratios have a single positive norm globally and are locally constant.
-/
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

namespace LineAtlas
namespace Reframe
variable {D : LineAtlas i r} (E : D.Reframe)

def ratio (p : Y) := ‖E.phase p p p‖

theorem phase_good (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ E.G b) :
    A.Good (E.phase a b) p :=
  (E.cross_good ha hb).comp (Atlas.regular_of_morphism i p)

theorem ratio_eq (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ E.G b) :
    E.ratio p = ‖E.phase a b p‖ := by
  have h : ‖D.t a p p‖ = 1 := D.unit _ _ _ ha (D.center p)
  have k : ‖E.atlas.t p b p‖ = 1 := E.unit _ _ _ (E.center p) hb
  rw [← E.phase_mul ha (E.center p) hb,← E.mul_phase ha (D.center p) (E.center p),
    norm_mul,norm_mul,h,k,one_mul,mul_one]
  rfl

theorem ratio_near (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ E.G b) :
    ∀ᶠ y in 𝓝 p, E.ratio y = ‖E.phase a b y‖ := by
  filter_upwards [i.val.base.hom.continuous.continuousAt.eventually
    ((D.G a ⊓ E.G b).isOpen.eventually_mem (show i.val.base p ∈ D.G a ⊓ E.G b from ⟨ha,hb⟩))]
    with y hy
  exact E.ratio_eq hy.1 hy.2

theorem local_ratio (p : Y) :
    ∃ f : Y → ℂ, A.Good f p ∧ ∀ᶠ y in 𝓝 p, E.ratio y = ‖f y‖ :=
  ⟨E.phase p p,E.phase_good (D.center p) (E.center p),
    E.ratio_near (D.center p) (E.center p)⟩

variable [CompactSpace Y] [ConnectedSpace Y]

theorem common_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ a b p, i.val.base p ∈ D.G a → i.val.base p ∈ E.G b →
      ‖E.phase a b p‖ = C := by
  obtain ⟨C,hC⟩ := norm_rigidity E.local_ratio
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  refine ⟨C,?_,fun a b p ha hb => (E.ratio_eq ha hb).symm.trans (hC p)⟩
  rw [← hC p]
  exact norm_pos_iff.mpr (E.phase_ne (D.center p) (E.center p))

theorem phase_const (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ E.G b) :
    ∀ᶠ y in 𝓝 p, E.phase a b y = E.phase a b p :=
  norm_local_constant E.local_ratio (E.phase_good ha hb) (E.ratio_near ha hb)

end Reframe

end LineAtlas
end
end KT3.CI
#print axioms KT3.CI.LineAtlas.Reframe.phase_good
#print axioms KT3.CI.LineAtlas.Reframe.ratio_eq
#print axioms KT3.CI.LineAtlas.Reframe.ratio_near
#print axioms KT3.CI.LineAtlas.Reframe.local_ratio
#print axioms KT3.CI.LineAtlas.Reframe.common_norm
#print axioms KT3.CI.LineAtlas.Reframe.phase_const
