import K2Directions
import CompactDiscs

/-! # Uniform analytic discs for the common scalar transition -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}

open JetEquations ANNS.ChapterIII.PowerSeries


namespace Patch
variable {e : Y → X} {U V : Opens Y}
    (P : Patch A AX e U n (r+1)) (Q : Patch A AX e V n (r+1))

/-- Pullback at an arbitrary point of a transverse line in the chart. -/
theorem disc_pull (p : Y) (v : H r) (s : ℂ)
    (hs : P.split.symm (P.d p,s • ray v) ∈ P.c.target)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X → E}
    (hf : AX.Good f (P.fromProd (p,s • ray v))) :
    AnalyticAt ℂ (fun t : ℂ => f (P.fromProd (p,t • ray v))) s := by
  let z (t : ℂ) := P.split.symm (P.d p,t • ray v)
  have hz : AnalyticAt ℂ z s :=
    (P.split.symm.analyticAt _).comp (analyticAt_const.prod (analyticAt_id.smul analyticAt_const))
  have ha : AnalyticAt ℂ (f ∘ P.c.symm) (P.c (P.c.symm (z s))) :=
    (Atlas.good_iff P.ambient (P.c.map_target hs)).mp hf
  exact ha.comp_of_eq hz (P.c.right_inv hs).symm

/-- The pullback on the base of the second chart is analytic wherever
both the ambient and the axis coordinates of that chart are valid. -/
theorem disc_output (p : Y) (v : H r) (s : ℂ)
    (hs : P.split.symm (P.d p,s • ray v) ∈ P.c.target)
    (hx : P.fromProd (p,s • ray v) ∈ Q.c.source)
    (hy : (Q.split (Q.c (P.fromProd (p,s • ray v)))).1 ∈ Q.d.target)
    (f : Y → ℂ) (hf : A.Good f (Q.toProd (P.fromProd (p,s • ray v))).1) :
    AnalyticAt ℂ (fun t : ℂ => f (Q.toProd (P.fromProd (p,t • ray v))).1) s := by
  have hg := P.disc_pull p v s hs (f := Q.c) (Atlas.good_chart Q.ambient hx)
  let w (t : ℂ) := (Q.split (Q.c (P.fromProd (p,t • ray v)))).1
  have hw : AnalyticAt ℂ w s := analyticAt_fst.comp ((Q.split.analyticAt _).comp hg)
  have ha : AnalyticAt ℂ (f ∘ Q.d.symm) (Q.d (Q.d.symm (w s))) :=
    (Atlas.good_iff Q.axis (Q.d.map_target hy)).mp hf
  exact ha.comp_of_eq hw (Q.d.right_inv hy).symm

end Patch

namespace Cover
variable (P : Cover D n U)

def Disc (j k : J) (v : H r) (O : Opens Y) (p : Y) (s : ℂ) : Prop :=
  let x := fun t : ℂ => (P.chart j).fromProd (p,t • ray v)
  let y := fun t : ℂ => ((P.chart k).toProd (x t)).1
  let b := fun t : ℂ => D.factor (P.g k) (P.g j) (x t)
  AnalyticAt ℂ b s ∧ ‖b s‖ ≤ 2 ∧ y s ∈ O ∧
    ∀ f : Y → ℂ, A.Good f (y s) → AnalyticAt ℂ (f ∘ y) s

theorem disc_near (v : H r) {O : Opens Y} (hj : p ∈ U j) (hk : p ∈ U k) (ho : p ∈ O) :
    ∀ᶠ z : Y × ℂ in 𝓝 (p,0), P.Disc j k v O z.1 z.2 := by
  let B := P.chart j
  let C := P.chart k
  let l (z : Y × ℂ) : Y × H (r+1) := (z.1,z.2 • ray v)
  have hl : Tendsto l (𝓝 (p,0)) (𝓝 (p,0)) := by
    have hh : Continuous l := by unfold l; fun_prop
    simpa [l] using hh.tendsto (p,0)
  have hx := (B.from_tendsto hj).comp hl
  have h1 := ((B.unsplit_tendsto hj).comp hl).eventually
    (B.c.open_target.eventually_mem (B.c.map_source (B.trace p hj).1))
  have h2 := hx.eventually (C.c.open_source.eventually_mem (C.trace p hk).1)
  have h3 := (continuousAt_fst.tendsto.comp ((C.split_tendsto hk).comp hx)).eventually
    (C.d.open_target.eventually_mem (C.d.map_source (C.trace p hk).2.1))
  have h4 := (continuousAt_fst.tendsto.comp ((C.to_tendsto hk).comp hx)).eventually
    (O.isOpen.eventually_mem ho)
  have hg := D.factor_good (P.sub k p hk) (P.sub j p hj)
  have hu : ‖D.factor (P.g k) (P.g j) (i.val.base p)‖ = 1 :=
    D.unit _ _ _ (P.sub k p hk) (P.sub j p hj)
  have h5 := (hg.continuousAt.norm.tendsto.comp hx).eventually
    (gt_mem_nhds (show ‖D.factor (P.g k) (P.g j) (i.val.base p)‖ < 2 by rw [hu]; norm_num))
  filter_upwards [h1,h2,h3,h4,h5,hx.eventually hg.near] with z hz hu' hv hw hn hgood
  exact ⟨B.disc_pull z.1 v z.2 hz hgood,le_of_lt hn,hw,
    fun f hf => B.disc_output C z.1 v z.2 hz hu' hv f hf⟩

end Cover

namespace Selection
variable [T2Space Y] [CompactSpace Y] {T : Opens X} (S : Selection D (n+1) T)

/-- For a fixed direction the mixed overlaps have a common closed disc.
The larger charts give the needed holomorphic extensions past their closures. -/
theorem k2_discs (v : H r) :
    ∃ R M : ℝ, 0 < R ∧ 1 ≤ M ∧ ∀ j k p, p ∈ S.base j → p ∈ S.inner k →
      let x := fun s : ℂ => (S.main.chart j).fromProd (p,s • ray v)
      let y := fun s : ℂ => ((S.main.chart k).toProd (x s)).1
      let b := fun s : ℂ => D.factor (S.g k) (S.g j) (x s)
      ∀ s ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ b s ∧ ‖b s‖ ≤ M ∧ y s ∈ S.base k ∧
        ∀ f : Y → ℂ, A.Good f (y s) → AnalyticAt ℂ (f ∘ y) s := by
  let K (j k : Fin S.count) := closure (S.base j : Set Y) ∩ closure (S.inner k : Set Y)
  have h : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j k p, p ∈ K j k → S.atlas.Disc j k v (S.base k) p s := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    have hK : IsCompact (K j k) := (isClosed_closure.inter isClosed_closure).isCompact
    apply KT3.Leading.compact_tube hK (S.atlas.Disc j k v (S.base k))
    intro p hp
    have hk := S.inside k hp.2
    exact S.atlas.disc_near v (S.small j hp.1) (S.small k (subset_closure hk)) hk
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨R,2,hR,by norm_num,?_⟩
  intro j k p hj hk x y b s hs
  exact hsub hs j k p ⟨subset_closure hj,subset_closure hk⟩

end Selection

end
end KT3.CI
#print axioms KT3.CI.Patch.disc_pull
#print axioms KT3.CI.Patch.disc_output
#print axioms KT3.CI.Cover.disc_near
#print axioms KT3.CI.Selection.k2_discs
