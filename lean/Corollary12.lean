import CLPTExtension
import CLPTMonoMap
import IdealSubmersion

/-! # Corollary 1.2. The canonical section of a smooth closed hypersurface

The inclusion of the vanishing ideal into the structure sheaf gives
a section of its dual. In the dual frame of any ideal generator its
coefficient is exactly the local equation of the hypersurface.
-/

open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle ComplexTangent AnalyticGeometry
open KT3.IdealSequence KT3.LaurentFamily
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ} {i : A.object ⟶ AX.object}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))

namespace Hypersurface

/-- The divisor line [Y], formed from the actual ideal of the embedding. -/
abbrev divisorLine : HolBundle.Object AX 1 := Line.dual (idealLine hi bx by')

def divisorIso : (divisorLine hi bx by').sheaf ≅ InternalHom.dual (sheaf i) :=
  Presentation.Dual.iso (idealLine hi bx by').data ≪≫
    (InternalHom.dualFunctor AX.object.space.toRingedSpace).mapIso (idealLineIso hi bx by').op

/-- The ideal inclusion, viewed as a global section of [Y]. -/
def canonicalSection : sec (divisorLine hi bx by').sheaf ⊤ :=
  (divisorIso hi bx by').inv.val.app (op ⊤) (CLPT.idealSection i ⊤)

abbrev equations : Fin 1 → sec (divisorLine hi bx by').sheaf ⊤ :=
  fun _ => canonicalSection hi bx by'

variable {U : Opens X}

def divisorFrame (a : Frame (sheaf i) U) : Frame (divisorLine hi bx by').sheaf U :=
  CLPT.BundleFrame.move (divisorIso hi bx by') (CLPT.dualFrame a)

theorem canonical_local (a : Frame (sheaf i) U) :
    val (divisorFrame hi bx by' a) le_rfl (resM le_top (canonicalSection hi bx by')) =
      eqn a := by
  let e := divisorIso hi bx by'
  have he : e.hom.val.app (op ⊤) (canonicalSection hi bx by') = CLPT.idealSection i ⊤ :=
    congrArg (fun f => f.val.app (op ⊤) (CLPT.idealSection i ⊤)) e.inv_hom_id
  change val (CLPT.dualFrame a) le_rfl
    (e.hom.val.app (op U) (resM le_top (canonicalSection hi bx by'))) = _
  rw [← CLPT.res_apply,he]
  change val (CLPT.dualFrame a) le_rfl (CLPT.idealSection i U) = _
  rw [CLPT.idealSection_val,Descent.Atlas.idR]

theorem canonical_components (a : Frame (sheaf i) U) (x : X) (j : Fin 1) :
    components (equations hi bx by') (divisorFrame hi bx by' a) x j =
      Atlas.extend (eqn a) x :=
  congrArg (fun u : AX.Ring U => Atlas.extend u x) (canonical_local hi bx by' a)

theorem canonical_noOtherZeros : NoOtherZeros i (equations hi bx by') := by
  intro x V b hx hz
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame (rank_one hi bx by') x
  apply (eqn_zero_iff hi a hu).mp
  rw [← canonical_components hi bx by' a x 0,components_change _ _ b hu hx,hz,smul_zero]
  rfl

theorem canonical_transverse : IsTransverse i bx (equations hi bx by') := by
  intro p
  let x : X := i.val.base p
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame (rank_one hi bx by') x
  let b := divisorFrame hi bx by' a
  refine ⟨U,b,hu,?_,?_⟩
  · funext j
    exact (canonical_components hi bx by' a x j).trans (IdealSequence.zero p hu a)
  let c := bx.coord x
  let F := components (equations hi bx by') b ∘ c.symm
  have hF : AnalyticAt ℂ F (c x) :=
    (Atlas.good_iff (bx.admitted x) (bx.mem x)).mp (components_good _ b hu)
  have h := (ContinuousLinearMap.proj 0 : H 1 →L[ℂ] ℂ).hasFDerivAt.comp
    (c x) hF.differentiableAt.hasFDerivAt
  have he : (ContinuousLinearMap.proj 0 : H 1 →L[ℂ] ℂ) ∘ F =
      Atlas.extend (eqn a) ∘ c.symm := by
    funext z
    exact canonical_components hi bx by' a _ 0
  rw [he] at h
  apply surjective_of_ne_zero_of_finrank_eq_one
    (f := (fderiv ℂ F (c x)).toLinearMap) (by rw [Module.finrank_pi,Fintype.card_fin])
  intro hz
  apply SerreRestriction.StepTwo.chart_grad hi a bx by' hu (bx.mem x)
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun f : H 1 => f 0) (LinearMap.congr_fun hz v)

end Hypersurface

/-- Infinite type for the hypersurface, using its canonical defining section. -/
def HypersurfaceInfiniteType : Prop := InfiniteType i (Hypersurface.equations hi bx by')

variable [CompactSpace X] [ConnectedSpace X] [ConnectedSpace Y]

/-- The hypersurface corollary with no choice of ambient line or section. -/
theorem corollary_1_2 (g : Fundamental.Metric bx) (hk : g.Kahler)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (hinf : HypersurfaceInfiniteType hi bx by') :
    ∃ V : Opens X, (∀ p, i.val.base p ∈ V) ∧ FlatOn (Line.dual (idealLine hi bx by')).sheaf V := by
  have h := hypersurface_assertion hi bx by' g hk flat (Hypersurface.divisorLine hi bx by').rank
    (Hypersurface.canonical_transverse hi bx by') (Hypersurface.canonical_noOtherZeros hi bx by') hinf
  exact h.restrict (Hypersurface.divisorLine hi bx by').rank

end
end KT3.CI

#print axioms KT3.CI.Hypersurface.divisorIso
#print axioms KT3.CI.Hypersurface.canonicalSection
#print axioms KT3.CI.Hypersurface.canonical_local
#print axioms KT3.CI.Hypersurface.canonical_components
#print axioms KT3.CI.Hypersurface.canonical_noOtherZeros
#print axioms KT3.CI.Hypersurface.canonical_transverse
#print axioms KT3.CI.HypersurfaceInfiniteType
#print axioms KT3.CI.corollary_1_2
