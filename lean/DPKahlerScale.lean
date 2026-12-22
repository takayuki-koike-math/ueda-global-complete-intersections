import DPKahlerReference
import ANNS.ChapterIII.RadialKernel

/-! # Choosing a support and a single positive perturbation parameter by compactness -/

open TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open OneOne Jacobian NormalCoordinates Matrix
open scoped Matrix ComplexOrder ContDiff
namespace Kahler
open Plurisubharmonic Plurisubharmonic.Strict
open AnalyticGeometry.Exhaustion
open Ohsawa (kernel)

open Atlas Atlas.Pure
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X}
open Set
open scoped Topology

theorem compact_positive {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (G D : Y → Mat n) (hg : Continuous G) (hd : Continuous D)
    (hp : ∀ y, (G y).PosDef) (hh : ∀ y, (D y).IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ∀ y, (G y + t • D y).PosDef := by
  let M (z : ℝ × Y) := G z.2 - (-z.1) • D z.2
  have hc : Continuous M :=
    (hg.comp continuous_snd).sub (continuous_fst.neg.smul (hd.comp continuous_snd))
  have hm : ∀ z, (M z).IsHermitian := fun z =>
    (hp z.2).isHermitian.sub ((hh z.2).smul (show IsSelfAdjoint (-z.1) from star_trivial _))
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (Set.univ : Set Y), (M (t,y)).PosDef := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    exact ANNS.ChapterI.eventually_posDef M hc hm
      (show (M (0,y)).PosDef by simpa [M] using hp y)
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (h.filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨t,ht,fun y => by simpa [M] using he y trivial⟩

def disk (n : ℕ) (a : ℝ) := {w : H (n+1) | FubiniStudy.sq w ≤ a/2}

theorem disk_sub {a : ℝ} (ha : 0 < a) :
    disk n a ⊆ Metric.closedBall 0 (Real.sqrt a) := by
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((Mollifier.norm_bound z).trans
    ((show FubiniStudy.sq z ≤ a/2 from hz).trans (half_le_self ha.le)))

theorem disk_compact {a : ℝ} (ha : 0 < a) : IsCompact (disk n a) :=
  (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le FubiniStudy.smooth_sq.continuous continuous_const) (disk_sub ha)

variable (c : Center A p n)

theorem radius : ∃ a : ℝ, 0 < a ∧ disk n a ⊆ c.e.target := by
  have h0 : (0 : H (n+1)) ∈ c.e.target := c.zero ▸ c.e.map_source c.mem
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.e.open_target.mem_nhds h0)
  refine ⟨r^2,pow_pos hr _,(disk_sub (pow_pos hr 2)).trans ?_⟩
  rwa [Real.sqrt_sq hr.le]

theorem far_open [T2Space X] {a : ℝ} (ha : 0 < a) (hd : disk n a ⊆ c.e.target) :
    IsOpen {x | far c a x} := by
  have h : IsCompact (c.e.symm '' disk n a) :=
    (disk_compact ha).image_of_continuousOn (c.e.continuousOn_symm.mono hd)
  have e : {x | far c a x} = (c.e.symm '' disk n a)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨y,hy,rfl⟩
      have h' : a/2 < FubiniStudy.sq (c.e (c.e.symm y)) := hx (c.e.map_target (hd hy))
      rw [c.e.right_inv (hd hy)] at h'
      exact (not_lt.mpr hy) h'
    intro hx hs
    exact lt_of_not_ge fun hh => hx ⟨c.e x,hh,c.e.left_inv hs⟩
  rw [e]
  exact h.isClosed.isOpen_compl

variable {b : A.Pure (n+1)} (g : Fundamental.Metric b)

theorem downstairs_pos {z : H (n+1)} (hz : z ∈ c.e.target) :
    (b.matrixIn g.val c.e z).PosDef :=
  (Sylvester.posDef_pull _ (b.toPoint_ne c.admitted hz)).mpr (g.property.1 _)

def Stable (a t : ℝ) : Prop :=
  ∀ w ∈ c.e.target, Real.exp (threshold a - 3) ≤ FubiniStudy.sq w →
    (modified c g a t w).PosDef

theorem stable_scale {a : ℝ} (ha : 0 < a) (hd : disk n a ⊆ c.e.target) :
    ∃ t : ℝ, 0 < t ∧ Stable c g a t := by
  let K := disk n a ∩ {w | Real.exp (threshold a - 3) ≤ FubiniStudy.sq w}
  have hc : IsCompact K := (disk_compact ha).inter_right
    (isClosed_le continuous_const FubiniStudy.smooth_sq.continuous)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let G (w : K) := b.matrixIn g.val c.e w
  let D (w : K) := matrix (pole a) w.val
  have h0 {w : H (n+1)} (hs : Real.exp (threshold a - 3) ≤ FubiniStudy.sq w) : w ≠ 0 := by
    intro h
    have hp := (Real.exp_pos _).trans_le hs
    simp [h,FubiniStudy.sq] at hp
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    have hs := g.property.2 c.e c.admitted z (hd z.property.1)
    have h : ContinuousAt (b.matrixIn g.val c.e) z.val :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hs i j).continuousAt
    exact h.comp continuous_subtypeVal.continuousAt
  have hs (z : K) := (pole_smooth a (h0 z.property.2)).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hD : Continuous D := continuous_iff_continuousAt.mpr fun z =>
    (Levi.hessian_continuous (Hypersurface.smooth_lift (hs z))).comp continuous_subtypeVal.continuousAt
  obtain ⟨t,ht,hpos⟩ := compact_positive G D hG hD
    (fun z => downstairs_pos c g (hd z.property.1)) (fun z => hermitian (hs z))
  refine ⟨t,ht,?_⟩
  intro w hw hs'
  unfold modified
  rw [Pi.add_apply,matrix_smul ((pole_smooth a (h0 hs')).of_le (by simp))]
  by_cases h : w ∈ disk n a
  · exact hpos ⟨w,h,hs'⟩
  rw [zero_pole ha (lt_of_not_ge h),smul_zero,add_zero]
  exact downstairs_pos c g hw

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.compact_positive
#print axioms KT3.CI.DP.Blow.Kahler.disk_compact
#print axioms KT3.CI.DP.Blow.Kahler.radius
#print axioms KT3.CI.DP.Blow.Kahler.far_open
#print axioms KT3.CI.DP.Blow.Kahler.stable_scale
