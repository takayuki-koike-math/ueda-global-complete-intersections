import JetVectorSelection
import SliceRadialInverse
import CILineMaximum

/-! # Parallel homogeneous changes of the target of a defining system -/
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

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {B : Coordinates N ι} {u v a b : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y}



/-- Degree d+2 homogeneous coefficients parallel in the original charts.
The base patches need not be connected. -/
structure ParallelJet (N : Edges U Torus) (H : J → Y → Entries ι d → ℂ) : Prop where
  near : ∀ j p, p ∈ U j → ∀ᶠ y in 𝓝 p, H j y = H j p
  law : ∀ j k p, p ∈ U j → p ∈ U k → ∀ a,
    (transition N j k p)⁻¹ ^ (d+1) * H k p a = H j p a

def post (h : Entries ι d → ℂ) (z : ι → ℂ) := z + Term h z

def shift (u : System J ι Y) (H : J → Y → Entries ι d → ℂ) : System J ι Y :=
  fun j y z => post (H j y) (u j y z)

variable {H : J → Y → Entries ι d → ℂ}

theorem post_analytic (h : Entries ι d → ℂ) : AnalyticAt ℂ (post h) 0 := by
  have ha := JetInverse.polyBlock_analytic (A := fun _ : ℂ => h) (p := 0)
    (fun _ => analyticAt_const)
  have hb : AnalyticAt ℂ (Term h) 0 :=
    ha.comp_of_eq (f := fun z : ι → ℂ => ((0 : ℂ),z)) (analyticAt_const.prod analyticAt_id) rfl
  exact analyticAt_id.add hb

theorem post_zero (h : Entries ι d → ℂ) : post h 0 = 0 := by
  have ht : Term h 0 = 0 := JetInverse.polyBlock_zero (fun _ : ℂ => h) 0
  rw [post,ht,add_zero]

theorem post_derivative (h : Entries ι d → ℂ) :
    HasFDerivAt (post h) (ContinuousLinearMap.id ℂ (ι → ℂ)) 0 := by
  have hd := JetInverse.polyBlock_derivative (A := fun _ : ℂ => h) (p := 0)
    (fun _ => analyticAt_const)
  have he := hd.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) (0 : ι → ℂ))
  rw [ContinuousLinearMap.zero_comp] at he
  have ha := (hasFDerivAt_id (𝕜 := ℂ) (0 : ι → ℂ)).add he
  rw [add_zero] at ha
  exact ha

theorem ParallelJet.equivariant (h : ParallelJet N H) (hj : p ∈ U j) (hk : p ∈ U k)
    (z : ι → ℂ) :
    transition N j k p • post (H k p) z = post (H j p) (transition N j k p • z) := by
  let t := transition N j k p
  have ht : t ≠ 0 := transition_ne N j k p
  rw [post,post,smul_add]
  congr 1
  funext l
  have e : difference t (H j p) (H k p) = 0 :=
    funext fun a => sub_eq_zero.mpr (h.law j k p hj hk a)
  have he := difference_apply ht (H j p) (H k p) l (t • WithLp.toLp 2 z)
  rw [e,inv_smul_smul₀ ht] at he
  have hz : homogeneous (0 : Entries ι d → ℂ) l (t • WithLp.toLp 2 z) = 0 := by
    simp [homogeneous,block,coeff]
  rw [hz] at he
  exact sub_eq_zero.mp he.symm

theorem shift_tangent (hu : Tangent A (U j) (u j)) (h : ParallelJet N H) :
    Tangent A (U j) (shift u H j) := by
  intro p hp
  have hz := (hu p hp).2.1
  refine ⟨?_,by rw [shift,hz,post_zero],?_⟩
  · let c := (A.chart p).e
    have hg : AnalyticAt ℂ (localMap A p (u j)) (c p,0) := (hu p hp).1
    have he : localMap A p (u j) (c p,0) = 0 := by
      change u j (c.symm (c p)) 0 = 0
      rw [c.left_inv (A.mem p),hz]
    apply ((post_analytic (H j p)).comp_of_eq hg he).congr
    filter_upwards [((c.tendsto_symm (A.mem p)).comp continuousAt_fst.tendsto).eventually
      (h.near j p hp)] with z he'
    change post (H j p) (u j (c.symm z.1) z.2) = post (H j (c.symm z.1)) _
    exact congrArg (fun f => post f (u j (c.symm z.1) z.2)) he'.symm
  have hd := post_derivative (H j p)
  rw [← hz] at hd
  have he := hd.comp 0 (hu p hp).2.2
  rw [ContinuousLinearMap.id_comp] at he
  exact he

theorem joint_limit (hu : Tangent A V x) (hp : p ∈ V) :
    Tendsto (fun q : Y × (ι → ℂ) => x q.1 q.2) (𝓝 (p,0)) (𝓝 0) := by
  let c := (A.chart p).e
  have hg : AnalyticAt ℂ (localMap A p x) (c p,0) := (hu p hp).1
  have he : localMap A p x (c p,0) = 0 := by
    change x (c.symm (c p)) 0 = 0
    rw [c.left_inv (A.mem p),(hu p hp).2.1]
  have ht : Tendsto (fun z : Y × (ι → ℂ) => (c z.1,z.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have h := hg.continuousAt.tendsto.comp ht
  rw [he] at h
  apply h.congr'
  filter_upwards [continuousAt_fst.eventually (c.eventually_left_inverse (A.mem p))]
    with z hz
  exact congrArg (fun y => x y z.2) hz

theorem OfType.shift_by (hu : OfType A B m u) (h : ParallelJet N H) :
    OfType A B m (shift u H) := by
  refine ⟨fun j => shift_tangent (hu.tangent j) h,?_⟩
  intro j k p hj hk
  let t := transition N j k p
  obtain ⟨K,S,hS,hK⟩ := ((post_analytic (H j p)).contDiffAt (n := 1)).exists_lipschitzOnWith
  have h1 := joint_limit (hu.tangent j) hj
  have ha := B.along j k p hj hk
  have h2 := ((joint_limit (hu.tangent k) hk).comp ha).const_smul t
  rw [smul_zero] at h2
  refine IsBigO.trans (IsBigO.of_bound (K : ℝ) ?_) (hu.glue j k p hj hk)
  filter_upwards [h1 hS,h2 hS,continuousAt_fst.eventually (h.near j p hj),
    (continuousAt_fst.tendsto.comp ha).eventually (h.near k p hk)] with q hq hr he hf
  change H j q.1 = H j p at he
  change H k (B.base j k q) = H k p at hf
  rw [defect,shift,shift,he,hf,h.equivariant hj hk]
  simpa only [dist_eq_norm,Function.comp_apply,defect,t] using hK.dist_le_mul _ hr _ hq

end
end KT3.VectorJet
#print axioms KT3.VectorJet.post_analytic
#print axioms KT3.VectorJet.post_derivative
#print axioms KT3.VectorJet.ParallelJet.equivariant
#print axioms KT3.VectorJet.shift_tangent
#print axioms KT3.VectorJet.joint_limit
#print axioms KT3.VectorJet.OfType.shift_by
