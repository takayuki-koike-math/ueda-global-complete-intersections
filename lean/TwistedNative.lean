import AnnsDolbeaultExact
import ANNS.ChapterIII.DolbeaultHilbertComplex

/-! # Untwisted complex used in the construction of the twisted family

The two arrows and both adjoints are the ANNS Dolbeault operators on
global forms with their integral Hermitian pairings. Only the middle
space is transported to a separate space of smooth bundle sections.
-/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge FormTopology
open scoped InnerProductSpace

namespace KT3.NativeDolbeault
noncomputable section
open CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8300
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {A : Atlas X} {n r : ℕ}
    {b : A.Pure n} {B : HolBundle.Object A r} (g : Fundamental.Metric b)
    (h : (dualPresentation B).Metric) (D : Cover (dualPresentation B))
    (q : ℕ) {F : Type} [AddCommGroup F] [Module ℂ F]
    (e : F ≃ₗ[ℂ] D.Global n (q+1))

abbrev stage (q : ℕ) : L2Pairing (D.Global n q) :=
  L2Pairing.ofEmbedding (inclusionL g h D n q).toLinearMap (inclusionL_injective g h D n q)

def middle : L2Pairing F :=
  L2Pairing.ofEmbedding ((inclusionL g h D n (q+1)).toLinearMap.comp e.toLinearMap)
    ((inclusionL_injective g h D n (q+1)).comp e.injective)

theorem middle_pair (u v : F) :
    (middle g h D q e).pair u v =
      l2 g h ((dualPresentation B).asMixed ⊤ n (q+1) (D.readForm n (q+1) (e v)))
        ((dualPresentation B).asMixed ⊤ n (q+1) (D.readForm n (q+1) (e u))) :=
  embed_inner g h (globalTest D n (q+1) (e u)) (globalTest D n (q+1) (e v))

theorem stage_continuous (u : D.Global n q) : Continuous ((stage g h D q).pair u) := by
  change Continuous (fun v => ⟪inclusionL g h D n q u, inclusionL g h D n q v⟫_ℂ)
  exact continuous_const.inner (inclusionL g h D n q).continuous

theorem adjoint (u : D.Global n q) (v : D.Global n (q+1)) :
    (stage g h D (q+1)).pair (D.diff n q u) v =
      (stage g h D q).pair u (formalAdjoint g h D n q v) :=
  (dolbeaultPair g h n q).ibp (globalTest D n q u) (globalTest D n (q+1) v)

def complex : DolbeaultComplex (D.Global n q) F (D.Global n (q+1+1)) where
  prev := stage g h D q
  mid := middle g h D q e
  next := stage g h D (q+1+1)
  d := e.symm.toLinearMap.comp (D.diff n q)
  δ := (D.diff n (q+1)).comp e.toLinearMap
  dStar := (formalAdjoint g h D n q).comp e.toLinearMap
  δStar := e.symm.toLinearMap.comp (formalAdjoint g h D n (q+1))
  complex u := by
    change D.diff n (q+1) (e (e.symm (D.diff n q u))) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact (dualPresentation B).dbar_square (D.readForm n q u)
  adjoint u v := by
    change (stage g h D (q+1)).pair (e (e.symm (D.diff n q u))) (e v) = _
    rw [LinearEquiv.apply_symm_apply]
    exact adjoint g h D q u (e v)
  adjointNext u v := by
    change _ = (stage g h D (q+1)).pair (e u) (e (e.symm (formalAdjoint g h D n (q+1) v)))
    rw [LinearEquiv.apply_symm_apply]
    exact adjoint g h D (q+1) (e u) v

def read : DolbeaultRead (complex g h D q e) B n q where
  prev := D.readForm n q
  mid := e.trans (D.readForm n (q+1))
  next := D.readForm n (q+1+1)
  read_d u := congrArg (D.readForm n (q+1)) (e.apply_symm_apply (D.diff n q u))
  read_δ _ := rfl

end
end KT3.NativeDolbeault

#print axioms KT3.NativeDolbeault.middle_pair
#print axioms KT3.NativeDolbeault.stage_continuous
#print axioms KT3.NativeDolbeault.complex
#print axioms KT3.NativeDolbeault.read
