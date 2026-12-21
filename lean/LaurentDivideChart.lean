import LaurentDivideSections

/-! # Laurent coefficients of an actual meromorphic section in adapted coordinates

The regular datum is a holomorphic extension of the section multiplied by
the defining equation to the pole cap. Its pullback along the inverse of
the adapted chart provides the analytic numerator used in normal division.
-/
open CategoryTheory Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
open KT3.IdealSequence
noncomputable section
namespace KT3.SerreRestriction.StepTwo.DivisorSystem
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J Q : Type} {O : J → Opens Y}
    {D : DivisorSystem i O} {F : LaurentFamily A O Q}
    {u : Q} {j : J} {p : Y} {s : X → ℂ} {n : ℕ}

/-- The coordinate split used for normal division. -/
def scalarBlocks (n : ℕ) : H (n+1) ≃L[ℂ] H n × ℂ :=
  (Slice.blocks n 1).trans ((ContinuousLinearEquiv.refl ℂ (H n)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ))

def chartNumerator (c : OpenPartialHomeomorph X (H (n+1))) (v : X → ℂ) : H n × ℂ → ℂ :=
  (v ∘ c.symm) ∘ (scalarBlocks n).symm

def chartCoeff (ν : ℕ) (c : OpenPartialHomeomorph X (H (n+1)))
    (d : OpenPartialHomeomorph Y (H n)) (v : X → ℂ) (l : ℕ) (y : Y) : ℂ :=
  LaurentDivide.coeff ν (chartNumerator c v) l (d y)

variable (c : OpenPartialHomeomorph X (H (n+1))) (d : OpenPartialHomeomorph Y (H n))
    (v : X → ℂ)

theorem chartNumerator_read {x : X} (hx : x ∈ c.source) :
    chartNumerator c v (scalarBlocks n (c x)) = v x := by
  rw [chartNumerator,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
    Function.comp_apply,c.left_inv hx]

theorem chartNumerator_hol {x : X} (hc : AX.Admits ⟨n+1,c⟩) (hx : x ∈ c.source)
    (hv : AX.Good v x) : AnalyticAt ℂ (chartNumerator c v) (scalarBlocks n (c x)) := by
  have h : AnalyticAt ℂ (v ∘ c.symm) (c x) := (Atlas.good_iff hc hx).mp hv
  exact h.comp_of_eq ((scalarBlocks n).symm.analyticAt _) ((scalarBlocks n).symm_apply_apply _)

theorem chartCoeff_hol {x : X} {y : Y} (ν l : ℕ)
    (hc : AX.Admits ⟨n+1,c⟩) (hx : x ∈ c.source) (hv : AX.Good v x)
    (hd : A.Admits ⟨n,d⟩) (hy : y ∈ d.source)
    (he : scalarBlocks n (c x) = (d y,0)) : A.Good (chartCoeff ν c d v l) y := by
  have h := chartNumerator_hol c v hc hx hv
  rw [he] at h
  apply (Atlas.good_iff hd hy).mpr
  apply (LaurentDivide.analytic_coeff h ν l).congr
  filter_upwards [d.open_target.mem_nhds (d.map_source hy)] with z hz
  change _ = LaurentDivide.coeff ν (chartNumerator c v) l (d (d.symm z))
  rw [d.right_inv hz]

/-- The numerator is constructed in the actual adapted chart. The given
coefficient family records the normalization of the Laurent coefficients. -/
def Numerator.ofSection (hj : i.val.base p ∈ D.W j)
    (c : OpenPartialHomeomorph X (H (n+1))) (d : OpenPartialHomeomorph Y (H n))
    (v : X → ℂ) (hc : AX.Admits ⟨n+1,c⟩)
    (src : ∀ x ∈ D.W j, x ∈ c.source)
    (hd : D.base j (i.val.base p) ∈ d.source)
    (hw : ∀ x ∈ D.W j, D.w j x = Slice.last n 1 (c x) 0)
    (hz : ∀ x ∈ D.W j, d (D.base j x) = (Slice.blocks n 1 (c x)).1)
    (hv : AX.Good v (i.val.base p))
    (he : ∀ x ∈ D.W j, D.w j x ≠ 0 → v x = D.w j x ^ F.cap u * s x)
    (ha : ∀ l ≤ F.cap u, ∀ᶠ y in 𝓝 (D.base j (i.val.base p)),
      F.coeff u l j y = chartCoeff (F.cap u) c d v l y) :
    Numerator D F u j p s := by
  have h (x : X) (hx : x ∈ D.W j) :
      (d (D.base j x),D.w j x) = scalarBlocks n (c x) :=
    Prod.ext (hz x hx) (hw x hx)
  refine ⟨n,d,d.continuousAt hd,chartNumerator c v,?_,?_,ha⟩
  · have h₀ := h _ hj
    rw [show D.w j (i.val.base p) = 0 from IdealSequence.zero p hj (D.frame j)] at h₀
    rw [h₀]
    exact chartNumerator_hol c v hc (src _ hj) hv
  · filter_upwards [(D.W j).isOpen.mem_nhds hj] with x hx hn
    rw [h x hx,chartNumerator_read c v (src x hx),he x hx hn,inv_pow,
      mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ hn),one_mul]

end KT3.SerreRestriction.StepTwo.DivisorSystem
end
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.chartNumerator_read
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.chartNumerator_hol
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.chartCoeff_hol
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.Numerator.ofSection
