import ANNS.ChapterIII.PicardTorusTheorem
import CLPTAtlas

/-! # §2.2. The Hodge parameter in the natural topology on the Picard torus -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Picard AnalyticGeometry.Picard.Torus
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8500
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section

open KT3.KahlerOne KT3.LaurentFamily
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {n q : ℕ}

abbrev spaceProof (A : Atlas X) : IsComplexSpace A.object :=
  example_2_31_i A.manifold

abbrev Pic (A : Atlas X) := ↥(Pic0 (spaceProof A))

/-- Exactly the topology of ANNS III.2.138. -/
abbrev picTopology (A : Atlas X) : TopologicalSpace (Pic A) :=
  Picard.Torus.topology (periodGroup A.object) (formula_194 (spaceProof A))

attribute [local instance] picTopology
variable [MeasurableSpace X] [BorelSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hk : g.Kahler)

def parameter (a : Space g) : Pic A :=
  periodMap (spaceProof A) (realEquiv g hk ((CLPT.coordinates g hk).symm a))

theorem parameter_class (a : Space g) :
    (parameter g hk a).val = sheafI A.object (CLPT.gauge (X := X) g hk a) :=
  by
    let _ : CompactSpace A.object.space := inferInstanceAs (CompactSpace X)
    exact real_to_pic (spaceProof A) ((CLPT.coordinates g hk).symm a)

theorem parameter_zero : parameter g hk 0 = 0 := by
  rw [parameter,map_zero,map_zero,map_zero]

theorem local_parameter : IsLocalHomeomorph (parameter g hk) := by
  let _ := KahlerOne.finite g
  let _ := moduleTopology ℂ (Hs (O A.object) 1)
  let _ : IsModuleTopology ℂ (Hs (O A.object) 1) := ⟨rfl⟩
  let L := periodGroup A.object
  let f := canonicalChart g
  let e := (((CLPT.coordinates g hk).symm.trans (realEquiv g hk)).trans
    (f.restrictScalars ℝ)).toContinuousLinearEquiv
  let p := formula_194 (spaceProof A)
  have hp := (Picard.Torus.covering L f (periods_lattice g hk f)).isLocalHomeomorph
  have hq := (quotientHomeo L p).symm.isLocalHomeomorph
  have hh := hq.comp (hp.comp e.toHomeomorph.isLocalHomeomorph)
  have eq : (quotientHomeo L p).symm ∘ Picard.Torus.projection L f ∘ e.toHomeomorph =
      parameter g hk := by
    funext a
    let x := realEquiv g hk ((CLPT.coordinates g hk).symm a)
    change p.symm (QuotientAddGroup.mk (f.symm (f x))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact formula_194_mk _ _
  rwa [eq] at hh

end
end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.parameter_class
#print axioms KT3.CI.Deformation.parameter_zero
#print axioms KT3.CI.Deformation.local_parameter
