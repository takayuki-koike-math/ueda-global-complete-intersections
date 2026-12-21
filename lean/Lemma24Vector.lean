import JetVectorSelection
import JetVectorNeighborhood

/-! # The actual finite equations on open neighborhoods, in any positive codimension -/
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
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {B : Coordinates N ι} {u v a b : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y}


def HolAt (A : Atlas Y) (u : PatchMap ι Y) (q : Y × (ι → ℂ)) : Prop :=
  ∃ p : Y, q.1 ∈ (A.chart p).e.source ∧
    AnalyticAt ℂ (localMap A p u) ((A.chart p).e q.1,q.2)

omit [Nonempty ι] in
theorem near_hol (h : Regular A x p) :
    ∀ᶠ q : Y × (ι → ℂ) in 𝓝 (p,0), HolAt A x q := by
  let c := (A.chart p).e
  have hg : AnalyticAt ℂ (localMap A p x) (c p,0) := h
  have ht : Tendsto (fun q : Y × (ι → ℂ) => (c q.1,q.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  filter_upwards [ht.eventually hg.eventually_analyticAt,
    continuousAt_fst.eventually (c.open_source.eventually_mem (A.mem p))] with q hq hs
  exact ⟨p,hs,hq⟩

def OpenStage (A : Atlas Y) (B : Coordinates N ι) (F : Coefficients U ι)
    (m : ℕ) (u : System J ι Y) : Prop :=
  OfType A B m u ∧ ∀ j, ∃ D : Set (Y × (ι → ℂ)), IsOpen D ∧
    (∀ p, (p,0) ∈ D ↔ p ∈ U j) ∧ ∀ q ∈ D,
      HolAt A (u j) q ∧ q.1 ∈ U j ∧
      (u j q.1 q.2 = 0 ↔ q.2 = 0) ∧
      truncated F m j q.1 (u j q.1 q.2) = q.2 ∧
      u j q.1 (truncated F m j q.1 q.2) = q.2

omit [Nonempty ι] in
theorem open_stage {F : Coefficients U ι} (hf : Formal A B F) (m : ℕ) :
    ∃ u, OpenStage A B F m u := by
  obtain ⟨u,hu,he⟩ := hf.stage m
  refine ⟨u,hu,?_⟩
  intro j
  let G := {q : Y × (ι → ℂ) | HolAt A (u j) q ∧ q.1 ∈ U j ∧
      (u j q.1 q.2 = 0 ↔ q.2 = 0) ∧
      truncated F m j q.1 (u j q.1 q.2) = q.2 ∧ u j q.1 (truncated F m j q.1 q.2) = q.2}
  refine ⟨interior G,isOpen_interior,?_,fun _ h => interior_subset h⟩
  intro p
  refine ⟨fun hp => (show (p,0) ∈ G from interior_subset hp).2.1,fun hp => ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have ht := trunc_tangent hf.hol m j
  have hv := hu.tangent j
  have eq := patch_identity ht hv hp (fun y hy => ((he j).2 y hy).mono fun _ h => h.1)
  have eq' := patch_identity hv ht hp (fun y hy => ((he j).2 y hy).mono fun _ h => h.2)
  filter_upwards [near_hol (hv p hp).1,continuousAt_fst.eventually ((U j).isOpen.eventually_mem hp),
    eq,eq'] with q hq hq' he1 he2
  refine ⟨hq,hq',⟨?_,?_⟩,he1,he2⟩
  · intro hz
    exact he1.symm.trans ((congrArg (truncated F m j q.1) hz).trans (ht _ hq').2.1)
  · intro hz
    exact (congrArg (u j q.1) hz).trans (hv _ hq').2.1

omit [Nonempty ι] in
theorem empty_sum (F : Coefficients U ι) (j : J) (p : Y) (z : ι → ℂ) :
    truncated F 0 j p z = z := by
  ext l
  simp [truncated,part_apply]

def Compatible (A : Atlas Y) (B : Coordinates N ι) (F : Coefficients U ι) : Prop :=
  ∀ m, ∃ u, OpenStage A B F m u ∧
    ∀ d, m ≤ d → ∀ v, OfType A B d v → ∀ j p, p ∈ U j → Near (u j) (v j) p m

open KT3.FlatPicard
variable [CompactSpace Y] [ConnectedSpace Y]

theorem lemma_2_4_vector (cov : iSup U = ⊤) (cl : Cech.Closed N)
    (L : HolBundle.Object A 1) (hz : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)
    (nt : Nontorsion L) (h : Infinite A B) :
    (∃! F, Formal A B F) ∧ ∀ F, Formal A B F → Compatible A B F := by
  have neg := negative_of_nontorsion L cov N cl hz nt
  obtain ⟨F,hF⟩ := formal_exists cov cl neg h
  refine ⟨⟨F,hF,fun _ hg => formal_unique cov cl neg hg hF⟩,?_⟩
  intro G hg m
  obtain ⟨u,hu⟩ := open_stage hg m
  refine ⟨u,hu,?_⟩
  intro d le v hv j p hj
  exact close_near (hu.1.tangent j) (hv.tangent j)
    (fun _ hy => same_order cov cl neg hu.1 (hv.lower le) hy) hj

end
end KT3.VectorJet
#print axioms KT3.VectorJet.near_hol
#print axioms KT3.VectorJet.open_stage
#print axioms KT3.VectorJet.empty_sum
#print axioms KT3.VectorJet.lemma_2_4_vector
