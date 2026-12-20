import ComplexSlope
import SlopeNonzero

/-! # Horizontal vectors obtained by differentiating a normal panel -/

namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {gx : Fundamental.Metric bx}
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

namespace NormalCover
variable (F : NormalCover hi gx by') (k : Fin F.count)
    (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)
    {Z : Type} [TopologicalSpace Z] (c : Z → Y) {R : ℝ}
    (b : Z → Fin (2*(q+1)) → H (q+1))

/-- Cartesian coordinates of a local exponential in an integration chart. -/
def chartMap (p : H (q+1) × ℂ) : H (q+1+1) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (centers bx).chart j
    ((F.V k).exponentialMap ((by'.coord (F.point k)).symm p.1,p.2))

/-- The normal coordinate is kept fixed when pushing the horizontal vectors. -/
def horizontal (p : Z × ℂ) (l : Fin (2*(q+1))) : H (q+1+1) :=
  fderiv ℝ (F.chartMap k j) (by'.coord (F.point k) (c p.1),p.2) (b p.1 l,0)

theorem chartMap_apply (y : Y) (z : ℂ) (hk : y ∈ F.S k) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    F.chartMap k j (by'.coord (F.point k) y,z) =
      (centers bx).chart j ((F.V k).exponentialMap (y,z)) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have hy : y ∈ (by'.coord (F.point k)).source := (F.oriented k).sub hk
  simp only [chartMap,(by'.coord (F.point k)).left_inv hy]

theorem chartMap_smooth (y : Y) (z : ℂ) (hk : y ∈ F.S k) (hz : ‖z‖ < F.r)
    (hm : letI := by'.charted
          letI := bx.charted
          letI := bx.real ∞
          (F.V k).exponentialMap (y,z) ∈ ((centers bx).chart j).source) :
    ContDiffAt ℝ ∞ (F.chartMap k j) (by'.coord (F.point k) y,z) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  let a := by'.coord (F.point k)
  let p := (a y,z)
  let d := fun t : H (q+1) × ℂ => (a.symm t.1,t.2)
  have hy : y ∈ a.source := (F.oriented k).sub hk
  have he : d p = (y,z) := Prod.ext (a.left_inv hy) rfl
  have hd : ContMDiffAt 𝓘(ℝ,H (q+1) × ℂ)
      (ModelWithCorners.prod 𝓘(ℝ,H (q+1)) 𝓘(ℝ,ℂ)) ∞ d p := by
    have ha := (contMDiffOn_chart_symm (I := 𝓘(ℝ,H (q+1))) (x := F.point k) (n := ∞)).contMDiffAt
      (a.open_target.mem_nhds (a.map_source hy))
    exact (ha.comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt
  have hf := (contMDiffAt_of_mem_maximalAtlas ((centers bx).modelCover.chart_smooth j) hm).comp
    (y,z) ((F.oriented k).smooth y hk z hz)
  rw [← he] at hf
  exact contMDiffAt_iff_contDiffAt.mp (hf.comp p hd)

omit [TopologicalSpace Z] in
theorem vertical_eq_chartMap (x : Z) (z v : ℂ) (hk : c x ∈ F.S k) (hz : ‖z‖ < F.r)
    (hm : letI := bx.charted
          F.pointAt k c (x,z) ∈ ((centers bx).chart j).source) :
    F.vertical k j c (x,z) v =
      fderiv ℝ (F.chartMap k j) (by'.coord (F.point k) (c x),z) (0,v) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let a := by'.coord (F.point k) (c x)
  have hf := F.chartMap_smooth k j (c x) z hk hz hm
  have he : (fun w => (centers bx).chart j (F.pointAt k c (x,w))) =
      (F.chartMap k j) ∘ (fun w => (a,w)) :=
    funext fun w => (F.chartMap_apply k j (c x) w hk).symm
  unfold vertical
  dsimp only
  rw [he]
  exact DFunLike.congr_fun (((hf.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a z)).fderiv) v

theorem horizontal_continuous (hc : Continuous c) (hk : ∀ x, c x ∈ F.S k)
    (hb : Continuous b) (hr : R ≤ F.r)
    (hm : MapsTo (F.pointAt k c) (cylinder Z R) (domain Q j)) :
    ContinuousOn (F.horizontal k j c b) (cylinder Z R) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let a := by'.coord (F.point k)
  intro p hp
  have h : c p.1 ∈ a.source := (F.oriented k).sub (hk p.1)
  have he : ContinuousAt (fun t : Z × ℂ => (a (c t.1),t.2)) p :=
    ((a.continuousAt h).comp (f := fun t : Z × ℂ => c t.1)
      (hc.comp continuous_fst).continuousAt).prodMk_nhds continuousAt_snd
  have hf := F.chartMap_smooth k j _ p.2 (hk p.1)
    ((mem_ball_zero_iff.mp hp.2).trans_le hr) (hm hp).1
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro l
  have hv : Continuous (fun t : Z × ℂ => (b t.1 l,(0:ℂ))) :=
    ((continuous_apply l).comp (hb.comp continuous_fst)).prodMk continuous_const
  exact ((hf.continuousAt_fderiv (by simp)).comp
    (f := fun t : Z × ℂ => (a (c t.1),t.2)) he).clm_apply hv.continuousAt

omit [TopologicalSpace Z] in
/-- At zero each horizontal derivative is the velocity of an actual curve on Y. -/
theorem horizontal_curve (x : Z) (l : Fin (2*(q+1))) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) :
    ∃ (g : ℝ → X) (L : ℝ →L[ℝ] H (q+1+1)),
      g 0 = i.val.base (c x) ∧ ContinuousAt g 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range i.val.base) ∧
      (letI := bx.charted
       HasFDerivAt ((centers bx).chart j ∘ g) L 0) ∧ L 1 = F.horizontal k j c b (x,0) l := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let a := by'.coord (F.point k)
  let p : H (q+1) × ℂ := (a (c x),0)
  let L := ContinuousLinearMap.toSpanSingleton ℝ (b x l,(0:ℂ))
  let w := fun t : ℝ => p + L t
  let g := fun t : ℝ => i.val.base (a.symm (w t).1)
  have h₀ : w 0 = p := by simp [w]
  have hy : c x ∈ a.source := (F.oriented k).sub hk
  have hw : HasFDerivAt w L 0 := L.hasFDerivAt.const_add p
  have hm' : (F.V k).exponentialMap (c x,0) ∈ ((centers bx).chart j).source := by
    rw [AngularFrame.exponentialMap_zero]
    exact hm.1
  have hh := F.chartMap_smooth k j (c x) 0 hk (norm_zero.trans_lt F.pos) hm'
  have he : ((centers bx).chart j ∘ g) = F.chartMap k j ∘ w := by
    funext t
    have h₂ : (w t).2 = 0 := by simp [w,p,L]
    simp only [comp_apply,g,chartMap,h₂,AngularFrame.exponentialMap_zero]
    rfl
  refine ⟨g,(fderiv ℝ (F.chartMap k j) p).comp L,?_,?_,Eventually.of_forall (fun t => ⟨_,rfl⟩),?_,?_⟩
  · change i.val.base (a.symm (w 0).1) = _
    rw [h₀]
    exact congrArg i.val.base (a.left_inv hy)
  · have ht : (w 0).1 ∈ a.target := by rw [h₀]; exact a.map_source hy
    exact (embedded hi).embedding.continuous.continuousAt.comp
      (f := fun t => a.symm (w t).1) ((a.continuousAt_symm ht).comp (f := fun t => (w t).1) hw.continuousAt.fst)
  · rw [he]
    have hd : HasFDerivAt (F.chartMap k j) (fderiv ℝ (F.chartMap k j) p) (w 0) := by
      rw [h₀]
      exact (hh.differentiableAt (by simp)).hasFDerivAt
    exact hd.comp 0 hw
  · rw [ContinuousLinearMap.comp_apply,show L 1 = (b x l,(0 : ℂ)) by simp [L]]
    rfl

/-- Compactness supplies the radius. All tangent vectors of the field are
components of the same Cartesian derivative in the panel coordinates. -/
theorem realize_horizontal [CompactSpace Z] (hc : Continuous c) (hk : ∀ x, c x ∈ F.S k)
    (hm : ∀ x, i.val.base (c x) ∈ domain Q j) (hb : Continuous b) :
    ∃ R : ℝ, 0 < R ∧ R ≤ F.r ∧ ∃ D : MovingChart.Field Q j Z R,
      D.f = F.pointAt k c ∧ D.vertical = F.vertical k j c ∧ D.h = F.horizontal k j c b := by
  obtain ⟨s,hs,hs',hd,_⟩ := F.common_disk k Q j c hc hk hm
  have ch := F.horizontal_continuous k Q j c b hc hk hb hs' hd
  obtain ⟨r,hr,hr',_,D,hD⟩ := F.realize k Q j c hc hk hm (F.horizontal k j c b) hs ch
    (fun x => F.slope_ne k Q j c x (hk x) (hm x))
    (fun x => F.slope_complex k Q j c x (hk x) (hm x) Complex.I)
    (fun x l => F.horizontal_curve k Q j c b x l (hk x) (hm x))
  exact ⟨r,hr,hr',D,hD⟩

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.chartMap_smooth
#print axioms KT3.SerreRestriction.NormalCover.vertical_eq_chartMap
#print axioms KT3.SerreRestriction.NormalCover.horizontal_continuous
#print axioms KT3.SerreRestriction.NormalCover.horizontal_curve
#print axioms KT3.SerreRestriction.NormalCover.realize_horizontal