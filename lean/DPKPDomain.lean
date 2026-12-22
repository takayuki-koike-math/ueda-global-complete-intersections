import DPKPProductTimes
import ANNS.ChapterIII.LineSectionZeros

/-! # §2.1. Multiplication by a nonzero global section is injective -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open KodairaEmbedding HolBundle.Presentation

open QuotientCoherence (germAt)
open LocalEquation
open scoped TensorProduct

theorem identity_of_restriction {R : LocRingSpC} [PreconnectedSpace R.space]
    (h : IsComplexManifold R) {M : Mod R} (c : Framing M) (s : sec M ⊤)
    (U : Opens R.space) (p : R.space) (hp : p ∈ U)
    (hz : resM (D := U) le_top s = 0) : s = 0 := by
  let i := (Section.covers c p).choose
  have hi : p ∈ c.family i := (Section.covers c p).choose_spec
  let V := U ⊓ c.family i
  have hv : p ∈ V := ⟨hp,hi⟩
  have he : resM (D := V) le_top s = 0 := by
    rw [← res_comp (show V ≤ U from inf_le_left) le_top,hz]
    exact map_zero _
  have hg : (Section.equations c s).germ p = 0 := by
    change germAt R hi (Section.localValue c s i) = 0
    rw [← germ_cut (show V ≤ c.family i from inf_le_right) hv,
      Section.restrict,he,map_zero,map_zero]
  exact Section.zero_of_germs c s fun q =>
    Along.zero_on h isPreconnected_univ (mem_univ _) hg q (mem_univ _)

variable {T : Stage} [T2Space T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

theorem times_injective (s : sec T.L.sheaf ⊤) (hs : s ≠ 0) (k : ℕ) :
    Function.Injective (times s k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  funext x
  let L := Line.power T.L k
  change ev L x.val u = 0
  by_contra hne
  obtain ⟨j,hj⟩ := L.data.cover x.val
  let e := L.data.localFrame j
  have hv : evalFrame L e x.val u ≠ 0 := mt (eval_zero_iff L e hj u).mp hne
  have hn : ∀ᶠ y in 𝓝 x.val, ev L y u ≠ 0 := by
    filter_upwards [(eval_good L e u hj).continuousAt.eventually_ne hv,
      (L.data.U j).isOpen.eventually_mem hj] with y hy hy'
    exact mt (eval_zero_iff L e hy' u).mpr hy
  obtain ⟨W,hh,ho,hx⟩ := mem_nhds_iff.mp hn
  let U : Opens T.X := ⟨W,ho⟩
  apply hs
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  obtain ⟨c⟩ := (Framing.frames_iff (M := T.L.sheaf)).mpr T.L.rank
  apply identity_of_restriction T.A.manifold c s U x.val hx
  apply (T.L.data.fromSheaf U).injective
  rw [map_zero]
  apply Subtype.ext
  funext y
  change sectionAt T.L s y.val = 0
  have heq := times_value s k u y.val
  rw [hu,map_zero] at heq
  have hn' : ev L y.val u ≠ 0 := hh y.property
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hn'
  let P := (TensorProduct.lid ℂ (T.L.V y.val)).toLinearMap.comp
    (TensorProduct.map f (LinearMap.id : T.L.V y.val →ₗ[ℂ] T.L.V y.val))
  have he : f (ev L y.val u) • sectionAt T.L s y.val = 0 :=
    (congrArg P heq.symm).trans (map_zero P)
  exact (smul_eq_zero.mp he).resolve_left hf

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.times_injective
