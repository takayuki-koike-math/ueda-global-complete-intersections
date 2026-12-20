import ExteriorPullChange

/-! # Local branches of the polar product and their overlap calculation

The branch contains all points of the chosen chart domain off the divisor.
In the numerator and test form use the actual change of presentation.
The denominator transforms by the transition coefficient of the ideal.
-/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


namespace PolarRead
variable {hi gx gy S} {C : Charts gx gy Ω P t}
    {j k : C.F.C.Index} {z w : C.F.E}
    (K : PolarRead hi gx gy S C j z) (L : PolarRead hi gx gy S C k w)

omit [T2Space Y] in
theorem denominator_smooth : ContDiffOn ℝ ∞ K.denominator K.J.T := by
  intro y hy
  have hd : AnalyticAt ℂ (K.D.equation (eqn K.r)) (K.J.φ y) :=
    K.D.a.val.analytic (K.J.into hy)
      (Atlas.extend_good (eqn K.r) (K.h (K.D.a.val.from_domain (K.J.into hy))))
  exact ((hd.contDiffAt.restrict_scalars ℝ).comp y
    (K.J.smooth.contDiffAt (K.J.openT.mem_nhds hy))).contDiffWithinAt

def domain := K.J.T ∩ K.denominator ⁻¹' ({0} : Set ℂ)ᶜ

omit [T2Space Y] in
theorem mem_domain {y : C.F.E} (hy : y ∈ K.J.T) :
    y ∈ K.domain ↔ (C.F.C.chart j).symm y ∉ Set.range i.val.base := by
  change (y ∈ K.J.T ∧ K.denominator y ≠ 0) ↔ _
  rw [and_iff_right hy,K.denominator_eq hy,ne_eq,eqn_zero_iff hi K.r (K.h (K.base y hy))]

omit [T2Space Y] in
theorem product_smooth (u : HolOne bx) (a : PoleForm hi bx by') :
    ContDiffOn ℝ ∞ (K.product u a) K.domain := by
  have hs : K.domain ⊆ K.J.T := Set.inter_subset_left
  have h₁ : ContDiffOn ℝ ∞ (K.J.numerator K.e K.h a) K.J.T :=
    pullLocal_smooth _ _ K.J.openT K.J.smooth K.J.into
  have h₂ : ContDiffOn ℝ ∞ (K.J.test (antiForm bx u)) K.J.T :=
    pullLocal_smooth _ _ K.J.openT K.J.smooth K.J.into
  have hd : ContDiffOn ℝ ∞ (fun y => (K.denominator y)⁻¹) K.domain :=
    (K.denominator_smooth.mono hs).inv (fun _ hy => hy.2)
  exact wedge_smooth _ _ (hd.smul (h₁.mono hs)) (h₂.mono hs)

def branch (u : HolOne bx) (a : PoleForm hi bx by') : LocalBranch C.F.E X (2*(q+1)+1) where
  c := C.F.C.chart j
  hc := C.F.C.modelCover.chart_smooth j
  T := K.domain
  openT := K.denominator_smooth.continuousOn.isOpen_inter_preimage
    K.J.openT isClosed_singleton.isOpen_compl
  target := Set.Subset.trans Set.inter_subset_left K.chart
  value := K.product u a
  smooth := K.product_smooth u a

def transition (x : X) : ℂ :=
  Atlas.extend (A := AX) (W := L.U ⊓ K.U)
    (Descent.Frame.coeff L.r K.r inf_le_left inf_le_right) x

/-- Compatibility of three local frames. This condition involves no
choice of Dolbeault representatives or integration coordinates. -/
def Paired : Prop :=
  ∀ x ∈ K.D.a.val.base, x ∈ L.D.a.val.base →
    K.D.a.val.coefficient L.D.a.val 0 0 x *
      (K.D.poleDisplay K.e K.h).val.coefficient (L.D.poleDisplay L.e L.h).val 0 0 x =
        K.transition L x

private theorem cancel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (α : Form E m) (β : Form E 1)
    (D : E →L[ℝ] E) {r s c f : ℂ} (h : r * s * f = c) (hc : c ≠ 0) (hf : f ≠ 0) :
    wedge (c⁻¹ • s • α.compContinuousLinearMap D) (r • β.compContinuousLinearMap D) =
      (wedge (f⁻¹ • α) β).compContinuousLinearMap D := by
  have he : (f⁻¹ • α).compContinuousLinearMap D = f⁻¹ • α.compContinuousLinearMap D := rfl
  have hr : c⁻¹ * s * r = f⁻¹ := by
    apply mul_right_cancel₀ hf
    rw [inv_mul_cancel₀ hf]
    calc
      _ = c⁻¹ * (r * s * f) := by ring
      _ = 1 := by rw [h,inv_mul_cancel₀ hc]
  rw [← wedge_pullback,he,← wedgeCLM_apply,← wedgeCLM_apply,smul_smul,
    map_smul,map_smul,smul_apply,smul_smul,mul_comm r,hr,map_smul,smul_apply]


omit [T2Space Y] in
theorem agrees (u : HolOne bx) (a : PoleForm hi bx by') (hp : K.Paired L) :
    (K.branch u a).Agrees (L.branch u a) := by
  intro y hy hx
  let τ := (C.F.C.chart j).symm.trans (C.F.C.chart k)
  let x := (C.F.C.chart j).symm y
  have ht : y ∈ τ.source := ⟨K.chart hy.1,hx.1⟩
  have hy₁ : y ∈ K.J.T := hy.1
  have hy₂ : τ y ∈ L.J.T := hx.2.1
  have hg : (C.F.C.chart k).symm (τ y) = x := (C.F.C.chart k).left_inv hx.1
  have ha : x ∈ K.D.a.val.base := K.base y hy₁
  have hb : x ∈ L.D.a.val.base := hg ▸ L.base (τ y) hy₂
  have hτ : DifferentiableAt ℝ τ y :=
    ((ANNS.SmoothChartLocalLp.transition_smooth _ _ (C.F.C.modelCover.chart_smooth j)
      (C.F.C.modelCover.chart_smooth k)).contDiffAt (τ.open_source.mem_nhds ht)).differentiableAt
      (by simp)
  have hf := (K.J.smooth.contDiffAt (K.J.openT.mem_nhds hy₁)).differentiableAt (by simp)
  have hG := (L.J.smooth.contDiffAt (L.J.openT.mem_nhds hy₂)).differentiableAt (by simp)
  have he : L.J.φ ∘ τ =ᶠ[𝓝 y] K.D.a.val.coords L.D.a.val ∘ K.J.φ := by
    filter_upwards [K.J.openT.mem_nhds hy₁,τ.open_source.mem_nhds ht,
      hτ.continuousAt.eventually (L.J.openT.eventually_mem hy₂)] with y' h₁ h₂ h₃
    have hx' : (C.F.C.chart k).symm (τ y') = (C.F.C.chart j).symm y' :=
      (C.F.C.chart k).left_inv h₂.2
    rw [Function.comp_apply,L.change _ h₃,hx',Function.comp_apply,K.change _ h₁]
    exact congrArg L.D.a.val.e (K.D.a.val.e.left_inv (K.D.a.val.source (K.base y' h₁))).symm
  have hn : K.J.numerator K.e K.h a y =
      (K.D.poleDisplay K.e K.h).val.coefficient (L.D.poleDisplay L.e L.h).val 0 0 x •
        ANNS.FormPullback.pullback τ (L.J.numerator L.e L.h a) y :=
    pullLocal_change (V := HolBundle.Presentation.Dual.bundle (idealBundle hi bx by').data)
      _ a (K.D.poleDisplay K.e K.h) (L.D.poleDisplay L.e L.h)
      ha hb hf hG hτ (K.change _ hy₁) he
  have hu : K.J.test (antiForm bx u) y =
      K.D.a.val.coefficient L.D.a.val 0 0 x •
        ANNS.FormPullback.pullback τ (L.J.test (antiForm bx u)) y :=
    pullLocal_change (V := line AX) _ (antiForm bx u) K.D.a L.D.a
      ha hb hf hG hτ (K.change _ hy₁) he
  have hden : K.transition L x * L.denominator (τ y) = K.denominator y := by
    rw [K.denominator_eq hy₁,L.denominator_eq hy₂,hg]
    exact (op_eq L.r K.r (L.h hb) (K.h ha)).eq_of_nhds.symm
  change K.product u a y =
    (L.product u a (τ y)).compContinuousLinearMap (fderiv ℝ τ y)
  rw [product,product,hn,hu]
  exact cancel _ _ _ ((congrArg (· * L.denominator (τ y)) (hp x ha hb)).trans hden)
    hy.2 hx.2.2

end PolarRead
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PolarRead.product_smooth
#print axioms KT3.SerreRestriction.PolarRead.agrees
