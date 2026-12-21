import JetVector

/-! # Arbitrary codimension, expressed in the original product coordinates

In chart j a point is (p,z). Its chart k coordinates are (base,normal).
The base may move with z. No common radius for the type witnesses is required.
The gluing error is measured on a neighborhood in the product, in the max norm.
-/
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


abbrev System (J ι : Type) [Fintype ι] (Y : TopCat.{0}) := J → PatchMap ι Y

structure Coordinates (N : Edges U Torus) (ι : Type) [Fintype ι] where
  base : J → J → Y × (ι → ℂ) → Y
  normal : J → J → Y × (ι → ℂ) → (ι → ℂ)
  along : ∀ j k p, p ∈ U j → p ∈ U k →
    Tendsto (fun q => (base j k q,normal j k q)) (𝓝 (p,0)) (𝓝 (p,0))
  bound : ∀ j k p, p ∈ U j → p ∈ U k →
    normal j k =O[𝓝 (p,0)] (fun q => ‖q.2‖)
  first : ∀ j k p, p ∈ U j → p ∈ U k → ∀ v : ι → ℂ,
    Scaled (fun t => normal j k (p,t • v)) ((transition N j k p)⁻¹ • v)

def defect (B : Coordinates N ι) (u : System J ι Y) (j k : J) (p : Y) (q : Y × (ι → ℂ)) :=
  transition N j k p • u k (B.base j k q) (B.normal j k q) - u j q.1 q.2

structure OfType (A : Atlas Y) (B : Coordinates N ι) (m : ℕ) (u : System J ι Y) : Prop where
  tangent : ∀ j, Tangent A (U j) (u j)
  glue : ∀ j k p, p ∈ U j → p ∈ U k →
    defect B u j k p =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ (m+2))

def Infinite (A : Atlas Y) (B : Coordinates N ι) : Prop :=
  ∀ m, ∃ u, OfType A B m u

def Inverse (A : Atlas Y) (U : J → Opens Y) (u v : System J ι Y) : Prop :=
  ∀ j, Tangent A (U j) (v j) ∧ ∀ p, p ∈ U j →
    ∀ᶠ z in 𝓝 (0 : ι → ℂ), u j p (v j p z) = z ∧ v j p (u j p z) = z

def Near (u v : PatchMap ι Y) (p : Y) (m : ℕ) :=
  (fun z : Y × (ι → ℂ) => u z.1 z.2 - v z.1 z.2)
    =O[𝓝 (p,0)] (fun z => ‖z.2‖ ^ (m+2))

variable {B : Coordinates N ι} {u v : System J ι Y}

omit [Nonempty ι] in
theorem OfType.lower (h : OfType A B m u) (hd : d ≤ m) : OfType A B d u := by
  refine ⟨h.tangent,?_⟩
  intro j k p hj hk
  refine (h.glue j k p hj hk).trans (IsBigO.of_bound 1 ?_)
  have hn : ∀ᶠ q : Y × (ι → ℂ) in 𝓝 (p,0), ‖q.2‖ < 1 :=
    continuous_snd.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [hn] with q hq
  rw [norm_pow,norm_pow,Real.norm_of_nonneg (norm_nonneg _),one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt hq) (by omega)

omit [Nonempty ι] in
theorem OfType.transfer (h : OfType A B m u) (hv : ∀ j, Tangent A (U j) (v j))
    (he : ∀ j p, p ∈ U j → Near (u j) (v j) p m) : OfType A B m v := by
  refine ⟨hv,?_⟩
  intro j k p hj hk
  have h1 := he j p hj
  have h2 := he k p hk
  unfold Near at h1 h2
  have h3 := ((h2.comp_tendsto (B.along j k p hj hk)).trans
    ((B.bound j k p hj hk).norm_left.pow (m+2))).const_smul_left (transition N j k p)
  refine ((h.glue j k p hj hk).sub (h3.sub h1)).congr' ?_ EventuallyEq.rfl
  filter_upwards with q
  simp only [Pi.smul_apply,Function.comp_apply,defect,smul_sub]
  abel

omit [Nonempty ι] in
theorem tangent_slice {V : Opens Y} {a : PatchMap ι Y} (h : Tangent A V a) (hp : p ∈ V) :
    AnalyticAt ℂ (a p) 0 := by
  have hc : AnalyticAt ℂ (localMap A p a) ((A.chart p).e p,0) := (h p hp).1
  have hs := hc.comp_of_eq (f := fun z : ι → ℂ => ((A.chart p).e p,z))
    (analyticAt_const.prod analyticAt_id) rfl
  simpa only [localMap,Function.comp_def,(A.chart p).e.left_inv (A.mem p)] using hs

end
end KT3.VectorJet
#print axioms KT3.VectorJet.OfType.lower
#print axioms KT3.VectorJet.OfType.transfer
#print axioms KT3.VectorJet.tangent_slice
