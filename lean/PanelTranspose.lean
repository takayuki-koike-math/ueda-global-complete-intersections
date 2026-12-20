import PanelExteriorBulk
import LinearCover
import TransverseStep

/-! # Naturality of the Serre pairing for the global residue sequence

Use the same boundary current on the metric tube to compare its bulk
and fiber limits. The local normal frames need no global trivialization. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff Manifold
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open SerreRestriction ResidueCohomology
open ResidueStalks (includePole)
open ResidueStalks.Global (residue adapted exact_sequence)


namespace Transverse

open NormalCover SerreTube

include hx hy in
theorem metric_residue_pairing (y : K by') (x : H1 AX) :
    pairing gx (Nat.add_comm 1 (q+1)) (connecting hi (adapted hi bx by') y) x =
      (SerreTube.factor * sign q) * pairing gy (Nat.add_comm 1 q) y (holLinear i x) := by
  obtain ⟨a,rfl⟩ := (conjugate gx hx).surjective x
  obtain ⟨w,s,θ,hs,hr,hθ,hw⟩ := actual_lift (bx := bx) hi y
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let P := (linearCover hi gx by').panels gy
  let ρ := SerreRestriction.radius hi gx by'
  have hc : Continuous ρ := by
    let := by'.charted
    let := bx.charted
    let := bx.real ∞
    exact (metricTube hi gx by').radius_continuous
  have hp : SerreTube.Positive gx ρ := by
    let := borel X
    let := by'.charted
    let := bx.charted
    let := bx.real ∞
    exact (image_ae_outside hi by' gx).mono fun _ h => (metricTube hi gx by').positive h
  have hl := Serre.Excision.limit (E := line AX) gx (antiCycle gx hx a).val w.val
    (S := outside ρ) (fun _ => isClosed_le continuous_const hc) (exhausts gx hp)
  have hl' : Tendsto (P.exteriorValue s a) (𝓝[>] (0:ℝ))
      (𝓝 (Serre.integral (E := line AX) gx (antiCycle gx hx a).val w.val)) := by
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)] with t ht h
    exact (P.exteriorValue_away s a ht h hx w hs).symm
  have hl'' : Tendsto (P.exteriorValue s a) (𝓝[>] (0:ℝ))
      (𝓝 ((SerreTube.factor * sign q) * pairing gy (Nat.add_comm 1 q)
        (CanonicalDual.project (iso A) by' q θ) (holLinear i (conjugate gx hx a)))) := by
    apply (P.metric_outer_pairing s a hy θ hx hr).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)] with t ht h
    rw [NormalCover.Panels.exteriorValue,dite_eq_left (show 0 < t ∧ t < P.radius from ⟨ht,h⟩)]
    exact (P.outer_boundary s a ht h).symm
  have he := tendsto_nhds_unique hl' hl''
  have hu : antiClass bx (antiCycle gx hx a) = conjugate gx hx a :=
    (dol_eq _ bx).trans (conjugate_class gx hx a).symm
  rw [integral_pairing,hu,hθ,hw] at he
  exact he

include hx hy in
theorem metric_residue_transpose (y : K by') :
    connecting hi (adapted hi bx by') y = (SerreTube.factor * sign q) • transpose gx gy (holLinear i) y := by
  apply sub_eq_zero.mp
  apply (nondeg gx (Nat.add_comm 1 (q+1))).1
  intro x
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_smul,LinearMap.smul_apply,
    smul_eq_mul,transpose_apply,metric_residue_pairing hi gx hx gy hy]

def metricCohomologyDuality : ResidueDuality (H1 AX) (H1 A)
    (Serre.Group AX (pole i bx) q) (K by') (K bx) (holLinear i) :=
  (duality gx gy (holLinear i) (p := residue hi bx by') (ImageComparison.onCanonical hi by' q)
    (exact_of_scaled gx gy (holLinear i) (exact_sequence hi bx by')
      (ImageComparison.onCanonical hi by' q) (mul_ne_zero SerreTube.factor_ne sign_ne)
      (metric_residue_transpose hi gx hx gy hy))).testFirst

end Transverse
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.Transverse.metric_residue_pairing
#print axioms KT3.LaurentFamily.Transverse.metric_residue_transpose
#print axioms KT3.LaurentFamily.Transverse.metricCohomologyDuality
