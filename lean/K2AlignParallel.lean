import K2AlignCoeff

/-! # Parallelism of the leading difference without a nonresonance condition -/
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



theorem parallel_coeff [CompactSpace Y] [ConnectedSpace Y] (cov : iSup U = ⊤)
    {f : J → Y → ℂ} (hf : Hol A U f)
    (ht : ∀ j k p, p ∈ U j → p ∈ U k → ‖f j p‖ = ‖f k p‖)
    (hj : p ∈ U j) : ∀ᶠ y in 𝓝 p, f j y = f j p := by
  have hc (y : Y) : ∃ j, y ∈ U j :=
    Opens.mem_iSup.mp (show y ∈ iSup U by rw [cov]; trivial)
  choose a ha using hc
  let F (y : Y) := ‖f (a y) y‖
  have h (j : J) (p : Y) (hp : p ∈ U j) : ∀ᶠ y in 𝓝 p, F y = ‖f j y‖ := by
    filter_upwards [(U j).isOpen.eventually_mem hp] with y hy
    exact ht (a y) j y (ha y) hy
  exact KT3.CI.norm_local_constant (fun y => ⟨f (a y),hf _ _ (ha y),h _ _ (ha y)⟩)
    (hf j p hj) (h j p hj)

theorem parallel_of_law [CompactSpace Y] [ConnectedSpace Y] (cov : iSup U = ⊤)
    {H : J → Y → Entries ι d → ℂ}
    (hh : ∀ a, Hol A U (fun j y => H j y a))
    (hl : ∀ j k p, p ∈ U j → p ∈ U k → ∀ a, (transition N j k p)⁻¹ ^ (d+1) * H k p a = H j p a) :
    ParallelJet N H := by
  refine ⟨?_,hl⟩
  intro j p hp
  have e (a : Entries ι d) : ∀ᶠ y in 𝓝 p, H j y a = H j p a := by
    refine parallel_coeff cov (hh a) ?_ hp
    intro j k p hj hk
    rw [← hl j k p hj hk a,norm_mul,norm_pow,norm_inv,unitary N j k p hj hk,inv_one,
      one_pow,one_mul]
  filter_upwards [eventually_all.mpr e] with y hy
  exact funext hy

theorem parallel_difference [CompactSpace Y] [ConnectedSpace Y] [Nonempty ι]
    (cov : iSup U = ⊤) (hu : OfType A B (d+1) u) (hv : OfType A B (d+1) v)
    (eq : ∀ j p, p ∈ U j → ∀ e, e < d → coeffAt (u j) p e = coeffAt (v j) p e) :
    ParallelJet N (fun j p => coeffAt (u j) p d - coeffAt (v j) p d) := by
  apply parallel_of_law (A := A) cov
  · intro a
    exact hol_sub (f := fun j p => coeffAt (u j) p d a) (g := fun j p => coeffAt (v j) p d a)
      (fun j _ hj => coeff_good (hu.tangent j) hj d a)
      (fun j _ hj => coeff_good (hv.tangent j) hj d a)
  intro j k p hj hk a
  have h := congrFun (ray_equation hu hv eq hj hk) a
  simp only [difference] at h
  rw [Pi.sub_apply,Pi.sub_apply,mul_sub]
  linear_combination h

end
end KT3.VectorJet
#print axioms KT3.VectorJet.parallel_coeff
#print axioms KT3.VectorJet.parallel_of_law
#print axioms KT3.VectorJet.parallel_difference
