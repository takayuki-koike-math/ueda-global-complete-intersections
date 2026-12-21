import JetVanishBlocks
import ANNS.ChapterIII.HardyMultilinear
import JetInverseGraph
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The first derivative of a homogeneous correction is zero on the zero section -/
open ANNS.ChapterIII ANNS.ChapterIII.Hardy Filter KT3.JetEquations
open scoped Topology Classical
namespace KT3.JetInverse
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}
    {ι : Type} [Fintype ι] {d m : ℕ}

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Homogeneity in the fiber alone controls the differential in every direction. -/
theorem zero_linear {b : E × F → G} (ha : AnalyticAt ℂ b (p,0))
    (hs : ∀ (x : E) (t : ℂ) (v : F), b (x,t • v) = t ^ (d+2) • b (x,v)) :
    HasFDerivAt b (0 : E × F →L[ℂ] G) (p,0) := by
  have hz (x : E) : b (x,0) = 0 := by simpa using hs x 0 0
  let L := fderiv ℂ b (p,0)
  have hL : HasFDerivAt b L (p,0) := ha.differentiableAt.hasFDerivAt
  have base (x : E) : L (x,0) = 0 := by
    have h₁ := hL.comp p (hasFDerivAt_prodMk_left (𝕜 := ℂ) p (0 : F))
    have h₂ : HasFDerivAt (fun y : E => b (y,0)) (0 : E →L[ℂ] G) p := by
      simp only [hz]
      exact hasFDerivAt_const (𝕜 := ℂ) (0 : G) p
    exact DFunLike.congr_fun (h₁.unique h₂) x
  have fiber (v : F) : L (0,v) = 0 := by
    have hdir : HasDerivAt (fun t : ℂ => (p,t • v)) (0,v) 0 := by
      simpa only [one_smul] using
        (hasDerivAt_const (0 : ℂ) p).prodMk ((hasDerivAt_id' (0 : ℂ)).smul_const v)
    have h₁ : HasDerivAt (fun t : ℂ => b (p,t • v)) (L (0,v)) 0 := by
      have h' : HasFDerivAt b L (p,(0 : ℂ) • v) := by simpa using hL
      exact h'.comp_hasDerivAt 0 hdir
    have h₂ : HasDerivAt (fun t : ℂ => b (p,t • v)) 0 0 := by
      simp only [hs]
      simpa using (hasDerivAt_pow (d+2) (0 : ℂ)).smul_const (b (p,v))
    exact h₁.unique h₂
  have he : L = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,v⟩
    rw [show (x,v) = (x,(0 : F)) + (0,v) by simp,map_add,base,fiber,add_zero]
    rfl
  rw [← he]
  exact hL

/-- Evaluation in the ordinary coordinate vector space. -/
def polyBlock (A : E → Entries ι d → ℂ) (z : E × (ι → ℂ)) : ι → ℂ :=
  fun l => homogeneous (A z.1) l (WithLp.toLp 2 z.2)

variable {A : E → Entries ι d → ℂ}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem polyBlock_smul (A : E → Entries ι d → ℂ) (x : E) (t : ℂ) (v : ι → ℂ) :
    polyBlock A (x,t • v) = t ^ (d+2) • polyBlock A (x,v) := by
  funext l
  exact block_smul (coeff (A x) l) (d+2) t (WithLp.toLp 2 v)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem polyBlock_zero (A : E → Entries ι d → ℂ) (x : E) : polyBlock A (x,0) = 0 := by
  simpa using polyBlock_smul A x 0 0

theorem polyBlock_analytic (h : ∀ a, AnalyticAt ℂ (fun x => A x a) p) :
    AnalyticAt ℂ (polyBlock A) (p,0) := by
  apply (analyticAt_pi_iff (f := fun l z => polyBlock A z l)).mpr
  intro l
  refine Finset.analyticAt_fun_sum (indices ι (d+2))
    (f := fun a (z : E × (ι → ℂ)) => coeff (A z.1) l a * mono a (WithLp.toLp 2 z.2)) ?_
  intro a ha
  have hc : AnalyticAt ℂ (fun z : E × (ι → ℂ) => coeff (A z.1) l a) (p,0) := by
    simp only [coeff,dite_eq_left ha]
    exact (h (l,⟨a,ha⟩)).comp_of_eq analyticAt_fst rfl
  refine hc.mul (Finset.analyticAt_fun_prod Finset.univ
    (f := fun i (z : E × (ι → ℂ)) => z.2 i ^ (a i)) ?_)
  intro i _
  have he : AnalyticAt ℂ (fun z : E × (ι → ℂ) => z.2 i) (p,0) :=
    (analyticAt_pi_iff (f := fun i (z : E × (ι → ℂ)) => z.2 i)).mp analyticAt_snd i
  exact he.pow _

theorem polyBlock_derivative (h : ∀ a, AnalyticAt ℂ (fun x => A x a) p) :
    HasFDerivAt (polyBlock A) (0 : E × (ι → ℂ) →L[ℂ] (ι → ℂ)) (p,0) :=
  zero_linear (polyBlock_analytic h) (polyBlock_smul A)

end
end KT3.JetInverse

#print axioms KT3.JetInverse.zero_linear
#print axioms KT3.JetInverse.polyBlock_smul
#print axioms KT3.JetInverse.polyBlock_zero
#print axioms KT3.JetInverse.polyBlock_analytic
#print axioms KT3.JetInverse.polyBlock_derivative
