import PrincipalCorrectionGamma
import ANNS.ChapterIII.FiberCoefficientUnique

/-! # §4.1. Vanishing of the class and the constant-term equation

We take cohomology with the given coefficient sheaf, using the
same parallel frames as in the transition formula. -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Principal
noncomputable section
open KT3.SerreRestriction.StepTwo KT3.FlatPicard
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} {P : ProductCover i U n} {N : Edges U Torus}

variable {R : J → X → ℂ} (h : Extends P N R) (cl : Cech.Closed N)
    {M : Modules.Mod A.object.space.toRingedSpace}
    (b : ∀ j, Descent.Frame M (U j)) (cov : iSup U = ⊤)
    (hb : UedaEstimate.Bundle.Presents (R := A.object) b cov N)

def obstruction : CechOne.HOne M :=
  Twist.derived A b cov hb (hol_gamma h) (cocycle h cl)

def Corrects (f : J → Y → ℂ) : Prop :=
  Hol A U f ∧ ∀ j k p, p ∈ U j → p ∈ U k →
    transition N j k p * f k p - f j p = -gamma h j k p

private theorem hol_neg {f : J → Y → ℂ} (hf : Hol A U f) :
    Hol A U (fun j y => -f j y) := by
  intro j p hp
  simpa only [zero_sub] using Jet.sub (Jet.constant 0) (hf j p hp)

theorem zero_iff :
    obstruction h cl b cov hb = 0 ↔ ∃ f, Corrects h f := by
  rw [obstruction,Twist.derived_zero]
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨_,hol_neg hf,?_⟩
    intro j k y hj hk
    rw [← he j k y hj hk,mul_neg]
    ring
  · rintro ⟨f,hf,he⟩
    refine ⟨_,hol_neg hf,?_⟩
    intro j k y hj hk
    rw [mul_neg]
    linear_combination -(he j k y hj hk)

variable [CompactSpace Y] [ConnectedSpace Y]

include cl cov in
theorem unique (hne : Cech.classOf cov N cl ≠ 0)
    {f g : J → Y → ℂ} (hf : Corrects h f) (hg : Corrects h g) :
    ∀ j p, p ∈ U j → f j p = g j p := by
  apply primitive_unique cov cl hne hf.1 hg.1
  intro j k p hj hk
  rw [hf.2 j k p hj hk,hg.2 j k p hj hk]

/-- The value of the solution off its patch is immaterial, so state
uniqueness on the actual open sets. The nontriviality hypothesis refers
to the holomorphic line itself. -/
theorem solve (E : HolBundle.Object A 1)
    (hE : sheafI A.object (Cech.classOf cov N cl) = Line.cl E)
    (hne : Line.cl E ≠ 0)
    (hz : obstruction h cl _ cov (FlatPicard.presents E cov cl hE) = 0) :
    ∃ f, Corrects h f ∧ ∀ g, Corrects h g → ∀ j p, p ∈ U j → g j p = f j p := by
  have hn : Cech.classOf cov N cl ≠ 0 := by
    intro e
    exact hne (hE.symm.trans ((congrArg (sheafI A.object) e).trans (map_zero _)))
  obtain ⟨f,hf⟩ := (zero_iff h cl _ cov (FlatPicard.presents E cov cl hE)).mp hz
  exact ⟨f,hf,fun _ hg => unique h cl cov hn hg hf⟩

end
end KT3.CI.Principal
#print axioms KT3.CI.Principal.obstruction
#print axioms KT3.CI.Principal.zero_iff
#print axioms KT3.CI.Principal.unique
#print axioms KT3.CI.Principal.solve
