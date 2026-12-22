import ANNS.ChapterIII.KahlerCondition

/-! # Gluing local Kähler metrics using their common values on a dense set -/

open TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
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
open Atlas Atlas.Pure
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
  {S : Set X} {R : X → Mat n} {d e : OpenPartialHomeomorph X (H n)}
  {x : X} {z : H n}


structure Model (b : A.Pure n) (S : Set X) (R : X → Mat n)
    (d : OpenPartialHomeomorph X (H n)) (z : H n) where
  field : H n → Mat n
  pos : (field z).PosDef
  closed : extDeriv (NormalCoordinates.form field) z = 0
  near : ∀ᶠ w in 𝓝 z, Smooth field w ∧ (d.symm w ∈ S → field w = b.matrixIn R d w)

def Model.change (P : Model b S R e (e x)) (hd : A.Admits ⟨n,d⟩)
    (he : A.Admits ⟨n,e⟩) (hx : x ∈ d.source) (hy : x ∈ e.source) :
    Model b S R d (d x) where
  field := pullMetric P.field (between d e)
  pos := by
    apply (Sylvester.posDef_pull _ ((transition hd he).det_ne (at_point hx hy))).mpr
    rw [trans_at hx]
    exact P.pos
  closed := by
    apply (closed_pull_iff _ (transition hd he) (at_point hx hy)).mpr
    · rw [trans_at hx]
      exact P.closed
    rw [trans_at hx]
    exact P.near.self_of_nhds.1
  near := by
    have hp := P.near
    rw [← congrArg (fun u : H n => 𝓝 u) (trans_at hx e)] at hp
    have ht := at_point hx hy
    filter_upwards [(between d e).open_source.eventually_mem ht,
      ((between d e).continuousAt ht).eventually hp] with w hw hw'
    refine ⟨smooth_pull hw'.1 ((transition hd he).forward _ hw),fun h => ?_⟩
    have h' : e.symm (between d e w) = d.symm w := e.left_inv hw.2
    rw [b.matrix_change R hd he hw,pullMetric,pullMetric,hw'.2 (h'.symm ▸ h)]

theorem dense_eq (hs : Dense S) (hz : z ∈ d.target) {F G : H n → Mat n}
    (hf : Smooth F z) (hg : Smooth G z)
    (he : ∀ᶠ w in 𝓝 z, d.symm w ∈ S → F w = G w) : F z = G z := by
  have cf : ContinuousAt F z :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hf i j).continuousAt
  have cg : ContinuousAt G z :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hg i j).continuousAt
  by_contra h
  have ht : Tendsto d (𝓝 (d.symm z)) (𝓝 z) := by
    simpa only [d.right_inv hz] using (d.continuousAt (d.map_target hz)).tendsto
  obtain ⟨y,hy,hm,hu,hn⟩ := ((mem_closure_iff_frequently.mp (hs (d.symm z))).and_eventually
    ((d.open_source.eventually_mem (d.map_target hz)).and
      (ht.eventually (he.and ((cf.sub cg).eventually_ne (sub_ne_zero.mpr h)))))).exists
  exact hn (sub_eq_zero.mpr (hu (by rwa [d.left_inv hm])))

def Presented (b : A.Pure n) (S : Set X) (R : X → Mat n) : Prop :=
  ∀ x, ∃ d : OpenPartialHomeomorph X (H n),
    A.Admits ⟨n,d⟩ ∧ x ∈ d.source ∧ Nonempty (Model b S R d (d x))

theorem Presented.at_chart (h : Presented b S R) (hd : A.Admits ⟨n,d⟩) (hx : x ∈ d.source) :
    Nonempty (Model b S R d (d x)) := by
  obtain ⟨e,he,hy,⟨P⟩⟩ := h x
  exact ⟨P.change hd he hx hy⟩

def central (h : Presented b S R) (x : X) : Model b S R (b.coord x) (b.coord x x) :=
  Classical.choice (h.at_chart (b.admitted x) (b.mem x))

def extension (h : Presented b S R) (x : X) : Mat n :=
  (central h x).field (b.coord x x)

theorem extension_near (hs : Dense S) (h : Presented b S R)
    (hd : A.Admits ⟨n,d⟩) (hz : z ∈ d.target) (P : Model b S R d z) :
    b.matrixIn (extension h) d =ᶠ[𝓝 z] P.field := by
  filter_upwards [d.open_target.eventually_mem hz,P.near.eventually_nhds] with w hw hp
  let x := d.symm w
  let Q := (central h x).change hd (b.admitted x) (d.map_target hw) (b.mem x)
  have hn := Q.near
  rw [congrArg (fun u : H n => 𝓝 u) (show d x = w from d.right_inv hw)] at hn
  refine Eq.trans ?_ (dense_eq hs hw hn.self_of_nhds.1 hp.self_of_nhds.1 ?_)
  · change pull (extension h x) (b.toPoint d w) =
      pull ((central h x).field (between d (b.coord x) w)) (b.toPoint d w)
    rfl
  filter_upwards [hn,hp] with t ht hp'
  exact fun hx => (ht.2 hx).trans (hp'.2 hx).symm

theorem extend (hs : Dense S) (h : Presented b S R) :
    ∃ g : Fundamental.Metric b, g.Kahler ∧ ∀ x ∈ S, g.val x = R x := by
  have sm (d : OpenPartialHomeomorph X (H n)) (hd : A.Admits ⟨n,d⟩)
      (z : H n) (hz : z ∈ d.target) : Smooth (b.matrixIn (extension h) d) z := by
    obtain ⟨P⟩ := h.at_chart hd (d.map_target hz)
    rw [d.right_inv hz] at P
    intro i j
    apply (P.near.self_of_nhds.1 i j).congr_of_eventuallyEq
    exact (extension_near hs h hd hz P).mono fun _ e => congrArg (fun M : Mat n => M i j) e
  let g : Fundamental.Metric b := ⟨extension h,fun x => (central h x).pos,sm⟩
  refine ⟨g,fun x => (g.at_point_iff x).mpr ?_,fun x hx => ?_⟩
  · have he : NormalCoordinates.form (b.matrixIn g.val (b.coord x)) =ᶠ[𝓝 (b.coord x x)]
        NormalCoordinates.form (central h x).field := by
      filter_upwards [extension_near hs h (b.admitted x) ((b.coord x).map_source (b.mem x))
        (central h x)] with w hw
      change NormalCoordinates.form (b.matrixIn (extension h) (b.coord x)) w = _
      simp only [NormalCoordinates.form,hw]
    exact he.extDeriv_eq.trans (central h x).closed
  refine ((central h x).near.self_of_nhds.2 ?_).trans (b.matrix_self R x)
  rwa [(b.coord x).left_inv (b.mem x)]

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.Model.change
#print axioms KT3.CI.DP.Blow.Kahler.extension_near
#print axioms KT3.CI.DP.Blow.Kahler.extend
