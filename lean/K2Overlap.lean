import K2AlignPost
import JetVectorNeighborhood
import CIAtlasChanges

/-! # The overlap order of the inverse transformation, with moving base point -/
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



/-- A joint holomorphic map preserves the order of two arguments that
have the same moving base point. -/
theorem regular_contact {T : Type} {l : Filter T} {w : T → ℝ}
    {f : T → Y} {g h : T → ι → ℂ}
    (hx : Regular A x p) (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 0))
    (hh : Tendsto h l (𝓝 0)) (he : (fun u => g u - h u) =O[l] w) :
    (fun u => x (f u) (g u) - x (f u) (h u)) =O[l] w := by
  let c := (A.chart p).e
  have ha : AnalyticAt ℂ (localMap A p x) (c p,0) := hx
  obtain ⟨K,S,hS,hK⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht := (c.continuousAt (A.mem p)).tendsto.comp hf
  refine IsBigO.trans (IsBigO.of_bound (K : ℝ) ?_) he
  filter_upwards [(ht.prodMk_nhds hg) hS,(ht.prodMk_nhds hh) hS,
    hf.eventually (c.open_source.eventually_mem (A.mem p))] with u hgu hhu hu
  have hdist := hK.dist_le_mul _ hgu _ hhu
  change dist (x (c.symm (c (f u))) (g u)) (x (c.symm (c (f u))) (h u)) ≤
    (K : ℝ) * dist (c (f u),g u) (c (f u),h u) at hdist
  rwa [c.left_inv hu,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,
    dist_eq_norm] at hdist

theorem inverse_overlap (hu : OfType A B m u) (ha : ∀ j, Tangent A (U j) (a j))
    (hi : Inverse A U a u) (hj : p ∈ U j) (hk : p ∈ U k) :
    let t := transition N j k p
    let q (w : ι → ℂ) := (p,a j p w)
    (fun w => B.normal j k (q w) - a k (B.base j k (q w)) (t⁻¹ • w))
      =O[𝓝 0] (fun w => ‖w‖ ^ (m+2)) := by
  intro t q
  have hl : Tendsto q (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds (tangent_limit (ha j) hj)
  have ho : a j p =O[𝓝 0] (fun w => ‖w‖) := by
    simpa only [((ha j) p hj).2.1,sub_zero] using
      ((ha j) p hj).2.2.differentiableAt.isBigO_sub.norm_right
  let y := fun w => B.base j k (q w)
  let z := fun w => B.normal j k (q w)
  have hq : Tendsto (fun w => (y w,z w)) (𝓝 0) (𝓝 (p,0)) :=
    (B.along j k p hj hk).comp hl
  have he : (fun w => u k (y w) (z w) - t⁻¹ • w) =O[𝓝 0] (fun w => ‖w‖ ^ (m+2)) := by
    have hb := (hu.glue j k p hj hk).comp_tendsto hl
    refine ((hb.trans (ho.norm_left.pow (m+2))).const_smul_left t⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [(hi j).2 p hj] with w hw
    change t⁻¹ • (t • u k (y w) (z w) - u j p (a j p w)) = _
    rw [hw.2,smul_sub,inv_smul_smul₀ (show t ≠ 0 from transition_ne N j k p)]
  have hv : Tendsto (fun w : ι → ℂ => t⁻¹ • w) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (show Tendsto (fun w : ι → ℂ => w) (𝓝 0) (𝓝 0) from tendsto_id).const_smul t⁻¹
  have hb := regular_contact ((ha k) p hk).1 (continuousAt_fst.tendsto.comp hq)
    ((joint_limit (hu.tangent k) hk).comp hq) hv he
  have hc := patch_identity (ha k) (hu.tangent k) hk
    (fun p hp => ((hi k).2 p hp).mono fun _ h => h.1)
  apply hb.congr' _ EventuallyEq.rfl
  filter_upwards [hq.eventually hc] with w hw
  exact congrArg (fun f => f - a k (y w) (t⁻¹ • w)) hw

end
end KT3.VectorJet
#print axioms KT3.VectorJet.regular_contact
#print axioms KT3.VectorJet.inverse_overlap

open ANNS.ChapterIII.ComplexTangent KT3.VectorJet
namespace KT3.CI.Cover
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ} {D : LineAtlas i (r+1)}
    {J : Type} {U : J → Opens Y} {j k : J} {p : Y}

theorem k2_swap (P : Cover D n U) {F : Coefficients U (Fin (r+1))}
    (hf : Formal A P.changes.coordinates F) (m : ℕ) (hj : p ∈ U j) (hk : p ∈ U k) :
    let t := transition P.N j k p
    let q (w : H (r+1)) := P.swap j k (p,truncated F m j p w)
    (fun w => (q w).2 - truncated F m k (q w).1 (t⁻¹ • w))
      =O[𝓝 0] (fun w => ‖w‖ ^ (m+2)) := by
  obtain ⟨u,hu,hi⟩ := hf.stage m
  have hh := inverse_overlap (A := A) (B := P.changes.coordinates) (u := u)
    (a := truncated F m) (j := j) (k := k) (p := p) hu (trunc_tangent hf.hol m) hi hj hk
  exact hh

end
end KT3.CI.Cover
#print axioms KT3.CI.Cover.k2_swap
