import ExteriorNormalizedCharts

/-! # A compactly supported representative of the meromorphic coefficient

Use normalized pole frames with scalar coordinate one. On overlaps their
transition is exactly the ratio of the ideal equations. Thus the meromorphic
form itself glues before wedging with a one-form. -/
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

def Plain : Prop := K.Normalized ∧ ∀ x ∈ K.D.a.val.base, K.scalar x = 1

def poleValue (a : PoleForm hi bx by') (y : C.F.E) :=
  (K.denominator y)⁻¹ • K.J.numerator K.e K.h a y

def poleBranch (a : PoleForm hi bx by') : LocalBranch C.F.E X (2*(q+1)) where
  c := C.F.C.chart j
  hc := C.F.C.modelCover.chart_smooth j
  T := K.domain
  openT := K.denominator_smooth.continuousOn.isOpen_inter_preimage
    K.J.openT isClosed_singleton.isOpen_compl
  target := Set.Subset.trans Set.inter_subset_left K.chart
  value := K.poleValue a
  smooth := by
    have hs : K.domain ⊆ K.J.T := Set.inter_subset_left
    have h₁ : ContDiffOn ℝ ∞ (K.J.numerator K.e K.h a) K.J.T :=
      pullLocal_smooth _ _ K.J.openT K.J.smooth K.J.into
    have hd : ContDiffOn ℝ ∞ (fun y => (K.denominator y)⁻¹) K.domain :=
      (K.denominator_smooth.mono hs).inv (fun _ hy => hy.2)
    exact hd.smul (h₁.mono hs)

omit [T2Space Y] in
theorem pole_agrees (a : PoleForm hi bx by') (hk : K.Plain) (hl : L.Plain) :
    (K.poleBranch a).Agrees (L.poleBranch a) := by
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
  have hden : K.transition L x * L.denominator (τ y) = K.denominator y := by
    rw [K.denominator_eq hy₁,L.denominator_eq hy₂,hg]
    exact (op_eq L.r K.r (L.h hb) (K.h ha)).eq_of_nhds.symm
  have he' : K.scalar x = K.D.a.val.coefficient L.D.a.val 0 0 x * L.scalar x := by
    have e := K.D.a.val.coefficient_formula L.D.a.val hb (fun _ => 1) 0
    rw [Fin.sum_univ_one] at e
    exact e
  rw [hk.2 _ ha,hl.2 _ hb,mul_one] at he'
  have hp := K.paired L hk.1 hl.1 x ha hb
  rw [← he',one_mul] at hp
  have hc : (K.denominator y)⁻¹ * K.transition L x = (L.denominator (τ y))⁻¹ := by
    have h₁ : K.denominator y ≠ 0 := hy.2
    have h₂ : L.denominator (τ y) ≠ 0 := hx.2.2
    apply mul_right_cancel₀ h₂
    rw [mul_assoc,hden,inv_mul_cancel₀ h₁,inv_mul_cancel₀ h₂]
  change K.poleValue a y = (L.poleValue a (τ y)).compContinuousLinearMap (fderiv ℝ τ y)
  rw [poleValue,hn,hp,smul_smul,hc]
  rfl

end PolarRead

open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

variable {hi gx gy S} {C : Charts gx gy Ω P t}

omit [T2Space Y] in
theorem pole_extension (a : PoleForm hi bx by') {Λ : Set X} (hΛ : IsClosed Λ)
    (ho : Λ ⊆ (Set.range i.val.base)ᶜ)
    (h : ∀ x ∈ Λ, ∃ j z, ∃ K : PolarRead hi gx gy S C j z,
      K.Plain ∧ (C.F.C.chart j).symm z = x) :
    ∃ s : KT3.TubeTest C.F.C C.F.K (2*(q+1)),
      ∀ {j z} (K : PolarRead hi gx gy S C j z), K.Plain →
        (C.F.C.chart j).symm z ∈ Λ →
        coordinate (C.F.C.chart j) (scalarForm C.F.C s.val) =ᶠ[𝓝 z] K.poleValue a := by
  let I := Σ j z, { K : PolarRead hi gx gy S C j z // K.Plain }
  let B : I → LocalBranch C.F.E X (2*(q+1)) := fun r => r.2.2.val.poleBranch a
  have hg (r s : I) : (B r).Agrees (B s) :=
    r.2.2.val.pole_agrees s.2.2.val a r.2.2.property s.2.2.property
  let U := { x : X | ∃ r, (B r).At x }
  have hu : IsOpen U := by
    rw [show U = ⋃ r, {x : X | (B r).At x} by ext; simp [U]]
    exact isOpen_iUnion fun r =>
      (B r).c.continuousOn.isOpen_inter_preimage (B r).c.open_source (B r).openT
  have hs : Λ ⊆ U := by
    intro x hx
    obtain ⟨j,z,K,hk,rfl⟩ := h x hx
    refine ⟨⟨j,z,⟨K,hk⟩⟩,?_⟩
    change (K.poleBranch a).At _
    refine ⟨(C.F.C.chart j).map_target K.target,?_⟩
    change C.F.C.chart j ((C.F.C.chart j).symm z) ∈ K.domain
    rw [(C.F.C.chart j).right_inv K.target,K.mem_domain K.J.center]
    exact ho hx
  obtain ⟨s,hgerm⟩ := cutoff_extension C.F.C C.F.K hΛ
    hu hs (LocalBranch.glue B)
    (fun j _ hy hx => LocalBranch.smooth_glue B hg (C.F.C.chart j)
      (C.F.C.modelCover.chart_smooth j) hy hx)
  refine ⟨s,?_⟩
  intro j z K hk hx
  exact (hgerm j z K.target hx).trans
    (LocalBranch.germ B hg ⟨j,z,⟨K,hk⟩⟩ ((K.mem_domain K.J.center).mpr (ho hx)))

end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PolarRead.pole_agrees
#print axioms KT3.SerreRestriction.pole_extension
