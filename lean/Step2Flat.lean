import ANNS.ChapterI.ChartOpenForms
import ANNS.ChapterI.ScalarWedgeIdentities
import ANNS.ChapterI.ExteriorDerivativeSymbol

/-!
# Proposition 4.1, Step 2. The flat differential in a local scalar frame

All wedges are the actual shuffle products in ANNS Chapter I and d is
the exterior derivative of a field of continuous alternating maps.
The primitive may be defined only on the complement of the divisor.
-/
namespace KT3.Step2Flat
open ANNS ANNS.ScalarExteriorProduct
open Filter Topology
open scoped ContDiff
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :=
  E [⋀^Fin p]→L[ℝ] ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} {x : E} {U V : Set E}

/-- The signed right product implements the left wedge by a one-form
while keeping the output degree definitionally equal to p+1. -/
def left (a : Form E 1) : Form E p →L[ℝ] Form E (p+1) :=
  ((-1 : ℝ)^p) • ((wedgeRealCLM (p := p) (q := 1)).flip a)

theorem left_eq (a : Form E 1) (b : Form E p) :
    left a b = ((-1 : ℝ)^p) • wedge b a := rfl

theorem left_apply (a : Form E 1) (b : Form E p) (v : Fin (p+1) → E) :
    left a b v = wedge a b (v ∘ finCongr (Nat.add_comm 1 p)) := by
  rw [left_eq, ContinuousAlternatingMap.smul_apply, Complex.real_smul, wedge_comm]
  simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, mul_one, sign_cancel]

omit [FiniteDimensional ℝ E] in
theorem wedge_self (a : Form E 1) : wedge a a = 0 := by
  ext v
  have h : wedge a a v = (-1 : ℂ)^(1*1) * wedge a a v := wedge_comm a a v
  simp only [mul_one, pow_one, neg_one_mul] at h
  have he : (2 : ℂ) * wedge a a v = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

theorem left_square (a : Form E 1) (b : Form E p) : left a (left a b) = 0 := by
  have hz : wedge (wedge b a) a = 0 := by
    ext v
    rw [wedge_assoc, wedge_self, ← wedgeCLM_apply, map_zero]
    rfl
  rw [left_eq a b, map_smul, left_eq, hz, smul_zero]
  ext v
  rw [ContinuousAlternatingMap.smul_apply]
  change ((-1 : ℝ)^p) • (0 : ℂ) = 0
  exact smul_zero _

private theorem d_dualize {α : E → Form E 1} (ha : DifferentiableAt ℝ α x) :
    extDeriv (fun y => dualize (α y)) x = dualize (extDeriv α x) := by
  let L := (dualizeCLM (E := E) (q := 1)).restrictScalars ℝ
  let S : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) := (ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ
  have hd : fderiv ℝ (fun y => dualize (α y)) x = L.comp (fderiv ℝ α x) :=
    (L.comp_hasFDerivAt ha.hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  change _ = S (extDeriv α x v)
  simp only [extDeriv, hd, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    map_sum, map_zsmul]
  rfl

/-- Use the ANNS vector/dual Leibniz rule in degrees p and 1. -/
theorem d_wedge_closed {α : E → Form E 1} {A : E → Form E p}
    (ha : DifferentiableAt ℝ α x) (hA : DifferentiableAt ℝ A x) (hc : extDeriv α x = 0) :
    extDeriv (fun y => wedge (A y) (α y)) x = wedge (extDeriv A x) (α x) := by
  have hd : DifferentiableAt ℝ (fun y => dualize (α y)) x :=
    ((dualizeCLM (E := E) (q := 1)).restrictScalars ℝ).differentiableAt.comp x ha
  have h := ExteriorPairing.extDeriv_wedge A (fun y => dualize (α y)) hA hd
  have hz : dualize (0 : Form E (1+1)) = 0 := (dualizeLM (E := E) (q := 2)).map_zero
  have hr : ExteriorPairing.reindex (ExteriorProduct.rightSumEquiv p 1)
      (0 : E [⋀^(Fin p ⊕ Fin 2)]→L[ℝ] ℂ) = 0 :=
    (ExteriorPairing.reindexLM (E := E) (F := ℂ) (ExteriorProduct.rightSumEquiv p 1)).map_zero
  rw [d_dualize ha, hc, hz, ← ExteriorPairing.wedgeCLM_apply (A x), map_zero,
    hr, smul_zero, add_zero] at h
  exact h

theorem d_left_closed {α : E → Form E 1} {A : E → Form E p}
    (ha : DifferentiableAt ℝ α x) (hA : DifferentiableAt ℝ A x) (hc : extDeriv α x = 0) :
    extDeriv (fun y => left (α y) (A y)) x = -left (α x) (extDeriv A x) := by
  change extDeriv (((-1 : ℝ)^p) • (fun y => wedge (A y) (α y))) x = _
  rw [extDeriv_smul, d_wedge_closed ha hA hc, left_eq, pow_succ, mul_neg_one, neg_smul, neg_neg]


def covariant (α : E → Form E 1) (A : E → Form E p) : E → Form E (p+1) :=
  extDeriv A + fun y => left (α y) (A y)

theorem covariant_apply (α : E → Form E 1) (A : E → Form E p) (y : E) :
    covariant α A y = extDeriv A y + left (α y) (A y) := rfl

variable {α : E → Form E 1} {A : E → Form E p} {B : E → Form E (p+1)}

theorem left_smooth (ha : ContDiffOn ℝ ∞ α U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun y => left (α y) (A y)) U :=
  (wedge_smooth A α hA ha).const_smul ((-1 : ℝ)^p)

theorem covariant_smooth (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ α U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (covariant α A) U :=
  (ExteriorDerivative.contDiffOn_extDeriv E ℂ p ho hA).add (left_smooth ha hA)

/-- A closed scalar one-form gives a square-zero covariant differential
on every form degree. The closedness assumption is pointwise. -/
theorem covariant_square (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ α U)
    (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (hc : extDeriv α x = 0) :
    covariant α (covariant α A) x = 0 := by
  have hm := ho.mem_nhds hx
  have hd := ((ExteriorDerivative.contDiffOn_extDeriv E ℂ p ho hA).contDiffAt hm).differentiableAt
    (by simp)
  have hl := ((left_smooth ha hA).contDiffAt hm).differentiableAt (by simp)
  have h₁ := (ha.contDiffAt hm).differentiableAt (by simp)
  have h₂ := (hA.contDiffAt hm).differentiableAt (by simp)
  rw [covariant_apply, covariant_apply, covariant, extDeriv_add hd hl,
    extDeriv_extDeriv_apply (hA.contDiffAt hm) (by simp), zero_add,
    d_left_closed h₁ h₂ hc, map_add, left_square, add_zero, neg_add_cancel]

/-- B is smooth across the divisor, but A and the equation B = ∇A
are only needed on the dense open complement V. -/
theorem covariant_closed_extension (ho : IsOpen U) (hv : IsOpen V)
    (hs : V ⊆ U) (hd : U ⊆ closure V)
    (ha : ContDiffOn ℝ ∞ α U) (hc : ∀ x ∈ V, extDeriv α x = 0)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B U)
    (he : Set.EqOn B (covariant α A) V) :
    ∀ x ∈ U, covariant α B x = 0 := by
  have hz (y : E) (hy : y ∈ V) : covariant α B y = 0 := by
    have h : B =ᶠ[𝓝 y] covariant α A := (hv.eventually_mem hy).mono fun _ hz => he hz
    rw [covariant_apply, h.extDeriv_eq, h.eq_of_nhds]
    exact covariant_square hv (ha.mono hs) hA hy (hc y hy)
  intro y hy
  have : NeBot (𝓝[V] y) := mem_closure_iff_nhdsWithin_neBot.mp (hd hy)
  have h := ((covariant_smooth ho ha hB).continuousOn.continuousAt (ho.mem_nhds hy)).tendsto
  exact tendsto_nhds_unique (h.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x hx => (hz x hx).symm))


section Partition
variable {J : Type*}

omit [FiniteDimensional ℝ E] in
private theorem d_sum (s : Finset J) (f : J → E → Form E p)
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    extDeriv (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, extDeriv (f j) x := by
  simp only [extDeriv, fderiv_fun_sum hf]
  exact map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ) _ _

omit [FiniteDimensional ℝ E] in
private theorem d_partition_zero (s : Finset J) (χ : J → E → ℝ)
    (hχ : ∀ j ∈ s, DifferentiableAt ℝ (χ j) x)
    (hpart : ∀ᶠ y in 𝓝 x, ∑ j ∈ s, χ j y = 1) (b : Form E p) :
    ∑ j ∈ s, ExteriorSymbol.wedge (fderiv ℝ (χ j) x) b = 0 := by
  have he : (fun y => ∑ j ∈ s, χ j y) =ᶠ[𝓝 x] Function.const E 1 := hpart
  have hd : (∑ j ∈ s, fderiv ℝ (χ j) x) = 0 := by
    rw [← fderiv_fun_sum hχ, he.fderiv_eq, fderiv_const]
    rfl
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, ExteriorSymbol.wedge_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.smul_sum, ← Finset.sum_smul, ← sum_apply,
    hd, zero_apply, zero_smul, smul_zero]

/-- The partition identity at a point. One can use just the finitely
many active charts. The reference value b may come from any other chart. -/
theorem covariant_partition (s : Finset J) (χ : J → E → ℝ) (a : J → E → Form E p)
    (hχ : ∀ j ∈ s, DifferentiableAt ℝ (χ j) x)
    (ha : ∀ j ∈ s, DifferentiableAt ℝ (a j) x)
    (hpart : ∀ᶠ y in 𝓝 x, ∑ j ∈ s, χ j y = 1)
    (hclosed : ∀ j ∈ s, covariant α (a j) x = 0) (b : Form E p) :
    covariant α (fun y => ∑ j ∈ s, χ j y • a j y) x =
      ∑ j ∈ s, ExteriorSymbol.wedge (fderiv ℝ (χ j) x) (a j x - b) := by
  have hf : ∀ j ∈ s, DifferentiableAt ℝ (fun y => χ j y • a j y) x :=
    fun j hj => (hχ j hj).smul (ha j hj)
  rw [covariant_apply, d_sum s (fun j y => χ j y • a j y) hf,
    map_sum, ← Finset.sum_add_distrib]
  have hsub (j : J) :
      ExteriorSymbol.wedge (fderiv ℝ (χ j) x) (a j x - b) =
        ExteriorSymbol.wedge (fderiv ℝ (χ j) x) (a j x) -
        ExteriorSymbol.wedge (fderiv ℝ (χ j) x) b :=
    map_sub (ExteriorSymbol.wedgeCLM (fderiv ℝ (χ j) x) p) (a j x) b
  simp only [hsub, Finset.sum_sub_distrib, d_partition_zero s χ hχ hpart b, sub_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ExteriorSymbol.extDeriv_variable_smul (hχ j hj) (ha j hj), map_smul, add_assoc,
    ← smul_add, ← covariant_apply, hclosed j hj, smul_zero, add_zero]

/-- Combine the local partition identity and the dense extension
argument. A product that has already been extended smoothly is only
compared with the difference formula away from the divisor. -/
theorem partition_closed_extension (s : Finset J) (χ : J → E → ℝ) (a : J → E → Form E p)
    (ho : IsOpen U) (hv : IsOpen V) (hs : V ⊆ U) (hd : U ⊆ closure V)
    (hα : ContDiffOn ℝ ∞ α U) (hc : ∀ y ∈ V, extDeriv α y = 0)
    (hχ : ∀ j ∈ s, ContDiffOn ℝ ∞ (χ j) V)
    (ha : ∀ j ∈ s, ContDiffOn ℝ ∞ (a j) V)
    (hpart : ∀ y ∈ V, ∑ j ∈ s, χ j y = 1)
    (hclosed : ∀ y ∈ V, ∀ j ∈ s, covariant α (a j) y = 0)
    (hB : ContDiffOn ℝ ∞ B U)
    (he : ∀ y ∈ V, ∃ b : Form E p, B y =
      ∑ j ∈ s, ExteriorSymbol.wedge (fderiv ℝ (χ j) y) (a j y - b)) :
    ∀ y ∈ U, covariant α B y = 0 := by
  have hA : ContDiffOn ℝ ∞ (fun y => ∑ j ∈ s, χ j y • a j y) V :=
    ContDiffOn.sum (fun j hj => (hχ j hj).smul (ha j hj))
  apply covariant_closed_extension ho hv hs hd hα hc hA hB
  intro y hy
  obtain ⟨b,hb⟩ := he y hy
  have hm := hv.mem_nhds hy
  exact hb.trans (covariant_partition s χ a
    (fun j hj => ((hχ j hj).contDiffAt hm).differentiableAt (by simp))
    (fun j hj => ((ha j hj).contDiffAt hm).differentiableAt (by simp))
    ((hv.eventually_mem hy).mono hpart) (hclosed y hy) b).symm
end Partition

section OpenForms
open TopologicalSpace ANNS.OpenEuclideanForms

/-- The local operator on the same spaces used by ANNS.ChartOpenForms. -/
def nabla (W : Opens E) (a : Space (F := ℂ) W 1) (u : Space (F := ℂ) W p) :
    Space (F := ℂ) W (p+1) :=
  pack W (covariant a u) (covariant_smooth W.isOpen (smooth W a) (smooth W u))

theorem nabla_apply (W : Opens E) (a : Space (F := ℂ) W 1) (u : Space (F := ℂ) W p)
    (hx : x ∈ W) : nabla W a u x = d W u x + left (a x) (u x) := by
  rw [nabla, pack_apply_mem _ _ _ hx, d_apply_mem W u hx]
  rfl

theorem nabla_square (W : Opens E) (a : Space (F := ℂ) W 1) (ha : d W a = 0)
    (u : Space (F := ℂ) W p) : nabla W a (nabla W a u) = 0 := by
  apply ext_of_eqOn W
  intro x hx
  have hc : extDeriv (a : E → _) x = 0 := by
    rw [← d_apply_mem W a hx, ha]
    rfl
  have he : (nabla W a u : E → _) =ᶠ[𝓝 x] covariant a u :=
    pack_eventuallyEq W _ _ hx
  rw [nabla_apply W a _ hx, d_apply_mem W _ hx, he.extDeriv_eq, he.eq_of_nhds]
  exact covariant_square W.isOpen (smooth W a) (smooth W u) hx hc

/-- No regularity of the primitive on W ∖ O is required. -/
theorem nabla_closed_extension (W O : Opens E)
    (hs : (O : Set E) ⊆ W) (hd : (W : Set E) ⊆ closure (O : Set E))
    (a : Space (F := ℂ) W 1) (ha : d W a = 0)
    (u : Space (F := ℂ) O p) (v : Space (F := ℂ) W (p+1))
    (he : ∀ y ∈ O, v y = d O u y + left (a y) (u y)) : nabla W a v = 0 := by
  have hc : ∀ y ∈ O, extDeriv (a : E → _) y = 0 := by
    intro y hy
    rw [← d_apply_mem W a (hs hy), ha]
    rfl
  have h : Set.EqOn (v : E → _) (covariant a u) (O : Set E) := by
    intro y hy
    rw [he y hy, d_apply_mem O u hy]
    rfl
  apply ext_of_eqOn W
  intro y hy
  rw [nabla, pack_apply_mem _ _ _ hy]
  exact covariant_closed_extension W.isOpen O.isOpen hs hd (smooth W a) hc
    (smooth O u) (smooth W v) h y hy

end OpenForms

end
end KT3.Step2Flat

#print axioms KT3.Step2Flat.left_apply
#print axioms KT3.Step2Flat.left_square
#print axioms KT3.Step2Flat.d_left_closed
#print axioms KT3.Step2Flat.covariant_square
#print axioms KT3.Step2Flat.covariant_closed_extension
#print axioms KT3.Step2Flat.covariant_partition
#print axioms KT3.Step2Flat.partition_closed_extension
#print axioms KT3.Step2Flat.nabla_square
#print axioms KT3.Step2Flat.nabla_closed_extension
