import ParallelPatch

/-! # A parallel frame in rotated Laurent coordinates -/

namespace KT3
open Filter Topology Set Step2Flat
open scoped ContDiff ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6200

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {α β : E → Form E 1} {p : ℕ}

namespace TubeFrame
variable (T : TubeFrame U α β)

def rotate (a : ℂ) (ha : ‖a‖ = 1) : TubeFrame U α β :=
  { T with c := a * T.c, unit := by rw [norm_mul,ha,T.unit,one_mul] }

theorem rotate_eval (a : ℂ) (ha : ‖a‖ = 1) (y : E) :
    (T.rotate a ha).ε y = a * T.ε y :=
  mul_assoc _ _ _

end TubeFrame

/-- In one common chart, tⱼ is the unrotated transition from k to j.
The frame of k is T. The unit scalars bⱼ perform the Montel normalization. -/
structure LocalGauge (U : Set E) (α β : E → Form E 1) (J : Type) (k : J) where
  T : TubeFrame U α β
  b : J → ℂ
  phase : ∀ j, ‖b j‖ = 1
  t : J → ℂ
  unit : ∀ j, ‖t j‖ = 1
  self : t k = 1

namespace LocalGauge
variable {J : Type} {k : J} (G : LocalGauge U α β J k)

def frame (j : J) : TubeFrame U α β :=
  G.T.rotate (G.b j * (G.t j)⁻¹) (by rw [norm_mul,norm_inv,G.phase,G.unit,inv_one,mul_one])

theorem eval (j : J) (y : E) : (G.frame j).ε y = G.b j * (G.t j)⁻¹ * G.T.ε y :=
  G.T.rotate_eval _ _ _

def τ (j : J) := (G.b j)⁻¹ * G.t j * G.b k

theorem nz (j : J) : G.b j ≠ 0 := norm_ne_zero_iff.mp ((G.phase j).trans_ne one_ne_zero)

theorem nz_t (j : J) : G.t j ≠ 0 := norm_ne_zero_iff.mp ((G.unit j).trans_ne one_ne_zero)

theorem τ_norm (j : J) : ‖G.τ j‖ = 1 := by
  rw [τ,norm_mul,norm_mul,norm_inv,G.unit,G.phase,G.phase,inv_one,one_mul,one_mul]

theorem transition (j : J) (y : E) : (G.frame k).ε y = G.τ j * (G.frame j).ε y := by
  rw [G.eval,G.eval,G.self,inv_one,mul_one,τ]
  field_simp [G.nz j,G.nz_t j]

theorem coefficient (j : J) (y : E) (a : ℂ) :
    ((G.b j)⁻¹ * a) * (G.frame j).ε y = (G.t j)⁻¹ * a * G.T.ε y := by
  rw [G.eval]
  field_simp [G.nz j]

theorem quotient (j : J) {a b w r : ℂ} (h : G.t j * b - a = w * r) :
    G.τ j * ((G.b k)⁻¹ * b) - (G.b j)⁻¹ * a = w * ((G.b j)⁻¹ * r) := by
  rw [τ,mul_assoc _ (G.b k),mul_inv_cancel_left₀ (G.nz k),mul_assoc,← mul_sub,h]
  ring

end LocalGauge

variable [FiniteDimensional ℝ E]

theorem FullDegree.smul {z : List (Form E 1)} {u : Form E p} (h : FullDegree z u) (c : ℂ) :
    FullDegree z (c • u) := by
  obtain ⟨m,γ,e,rfl⟩ := h
  subst p
  refine ⟨m,c • γ,rfl,?_⟩
  change topWedge z (c • γ) = c • topWedge z γ
  induction z with
  | nil => rfl
  | cons a z ih => rw [topWedge,topWedge,ih,left_smul_form]

theorem closed_divide {n : ℕ} {N : E → Form E p} {z : E → Fin n → ℂ} {w : (Fin n → ℂ) → ℂ}
    {x : E} (hz : DifferentiableAt ℝ z x) (hw : AnalyticAt ℂ w (z x))
    (hn : w (z x) ≠ 0) (hd : DifferentiableAt ℝ N x) (hc : covariant β N x = 0)
    (ht : FullDegree (List.ofFn (chartOne (fderiv ℝ z x))) (N x)) :
    covariant β (fun y => (w (z y))⁻¹ • N y) x = 0 := by
  have ha := (hw.inv hn).differentiableAt
  have h := (ha.restrictScalars ℝ).comp x hz
  refine (covariant_complex_smul β h hd).trans ?_
  rw [ht.top.annihilates (dc_mem_chart hz ha EventuallyEq.rfl),hc,zero_add]
  ext v
  exact smul_zero _

end
end KT3
#print axioms KT3.LocalGauge.transition
#print axioms KT3.LocalGauge.coefficient
#print axioms KT3.LocalGauge.quotient
#print axioms KT3.FullDegree.smul
#print axioms KT3.closed_divide
