import JetMultiExpansionBound
import JetVanishBlocks

/-! # The normal Taylor expansion in arbitrary codimension

Slot d has total degree d+2. Each scalar expansion uses the actual
constant and first normal derivative. The components of the higher
homogeneous terms are indexed as in the coefficient equations.
-/
open Filter Set Metric Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Hardy Oka.Preparation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace KT3.NormalExpansion
noncomputable section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × W ι → ℂ} {x : E} {r : ℝ} {K : Set E}
    {P : FormalMultilinearSeries ℂ (W ι) ℂ}

open JetEquations

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem truncation_eq (hp : AnalyticAt ℂ (fun z => f (x,z)) 0)
    (m : ℕ) (v : W ι) :
    truncation (normalCoeff f x) (Finset.range (m+2)) v =
      f (x,0) + fderiv ℂ (fun z => f (x,z)) 0 v +
      ∑ d ∈ Finset.range m, block (normalCoeff f x) (d+2) v := by
  have h := has_series (f := f) (x := x) hp
  rw [truncation,Nat.add_comm m 2,Finset.sum_range_add,Finset.sum_range_succ,
    Finset.sum_range_one]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [normalCoeff,block_coefficients,block_coefficients,h.coeff_zero,h.fderiv_eq]
    rfl
  · exact Finset.sum_congr rfl (fun d _ => by rw [Nat.add_comm 2 d])

variable {g : E × W ι → ι → ℂ}

def terms (g : E × W ι → ι → ℂ) (y : E) (d : ℕ) (a : Entries ι d) : ℂ :=
  normalCoeff (fun p => g p a.1) y a.2.val

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem terms_apply (g : E × W ι → ι → ℂ) (y : E) (d : ℕ) (l : ι) (v : W ι) :
    homogeneous (terms g y d) l v =
      block (normalCoeff (fun p => g p l) y) (d+2) v := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff,dite_eq_left ha]
  rfl

variable [FiniteDimensional ℂ E]

theorem terms_analytic [Nonempty ι] (hg : ∀ l, AnalyticAt ℂ (fun p => g p l) (x,0))
    (d : ℕ) (a : Entries ι d) :
    AnalyticAt ℂ (fun y => terms g y d a) x :=
  normalCoeff_analytic (hg a.1) a.2.val

theorem expansion (hg : ∀ l, AnalyticAt ℂ (fun p => g p l) (x,0))
    (m : ℕ) (l : ι) :
    (fun p => g p l - (g (p.1,0) l + fderiv ℂ (fun z => g (p.1,z) l) 0 p.2 +
        ∑ d ∈ Finset.range m, homogeneous (terms g p.1 d) l p.2))
      =O[𝓝 (x,0)] (fun p => ‖p.2‖ ^ (m+2)) := by
  obtain ⟨r,hr,h⟩ := regular_box (hg l)
  refine (remainder_germ (hg l) (m+2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [continuousAt_fst.eventually
    (closedBall_mem_nhds x hr)] with p hp
  have ha := slice_regular h hp 0 (mem_closedBall_self hr.le)
  simp only [terms_apply,truncation_eq (f := fun p => g p l) (x := p.1) ha]

theorem expansion_zero (hg : ∀ l, AnalyticAt ℂ (fun p => g p l) (x,0))
    (hz : ∀ᶠ y in 𝓝 x, ∀ l, g (y,0) l = 0 ∧ fderiv ℂ (fun z => g (y,z) l) 0 = 0)
    (m : ℕ) (l : ι) :
    (fun p => g p l - ∑ d ∈ Finset.range m, homogeneous (terms g p.1 d) l p.2)
      =O[𝓝 (x,0)] (fun p => ‖p.2‖ ^ (m+2)) := by
  refine (expansion hg m l).congr' ?_ EventuallyEq.rfl
  filter_upwards [continuousAt_fst.eventually hz] with p hp
  rw [(hp l).1,(hp l).2,zero_apply,zero_add,zero_add]

end
end KT3.NormalExpansion
#print axioms KT3.NormalExpansion.truncation_eq
#print axioms KT3.NormalExpansion.terms_apply
#print axioms KT3.NormalExpansion.terms_analytic
#print axioms KT3.NormalExpansion.expansion
#print axioms KT3.NormalExpansion.expansion_zero
