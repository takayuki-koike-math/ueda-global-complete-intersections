import PoleLocal

/-! # Gluing the local polar forms on the complement of the divisor -/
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

variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}
variable (a : PoleForm hi bx by')

def dual (x : X) : Module.Dual ℂ ((idealBundle hi bx by').V x) :=
  (Q.poleFrame hi).write x (Pi.single 0 1)

omit [CompactSpace X] in
theorem dual_normal (hx : x ∈ Q.U) : dual hi Q x (idealValue hi bx by' Q.a hx) = 1 := by
  exact ((Q.frames hi hx).normalized x ⟨hx,Set.mem_univ x⟩).trans (Q.scalar_one x)

omit [CompactSpace X] in
theorem dual_change (hx : x ∈ Q.U) :
    dual hi R x = (Q.poleDisplay hi).coefficient (R.poleDisplay hi) 0 0 x • dual hi Q x := by
  let F := Q.poleFrame hi
  have he : F.read x (dual hi R x) = F.read x (dual hi R x) 0 • (Pi.single 0 1) := by
    funext l
    rw [show l = 0 from Subsingleton.elim _ _]
    simp
  have hs := F.write_read hx (dual hi R x)
  rw [he,map_smul] at hs
  exact hs.symm

omit [CompactSpace X] in
theorem equation_change (hx : x ∈ Q.U) (hy : x ∈ R.U) :
    (Q.poleDisplay hi).coefficient (R.poleDisplay hi) 0 0 x *
      Atlas.extend (eqn R.a) x = Atlas.extend (eqn Q.a) x := by
  have h : dual hi R x (idealValue hi bx by' Q.a hx) =
      Atlas.extend (A := AX) (W := R.U ⊓ Q.U)
        (Descent.Frame.coeff R.a Q.a inf_le_left inf_le_right) x := by
    rw [idealValue_change Q.a R.a hx hy,map_smul,dual_normal hi R hy,smul_eq_mul,mul_one]
  rw [dual_change hi Q R hx,LinearMap.smul_apply,dual_normal hi Q hx,smul_eq_mul,mul_one] at h
  rw [h]
  exact (op_eq R.a Q.a hy hx).eq_of_nhds.symm

def poleD : (dualPresentation (idealBundle hi bx by')).Inside ⊤ :=
  ⟨Q.poleDisplay hi,le_top⟩

def numerator := pullLocal (φ Q j) (2*(q+1)) (a.val (poleD hi Q) 0)

def value (z : H (q+1+1)) := (denom Q j z)⁻¹ • numerator hi Q j a z

theorem value_eq (hx : x ∈ domain Q j) :
    value hi Q j a (chosen bx j x) =
      (Atlas.extend (eqn Q.a) x)⁻¹ • Q.coefficient hi x (linear Q j x) a := by
  rw [value,denom, Function.comp_apply, (chosen bx j).left_inv hx.1, numerator,
    pullLocal_value _ _ _ (derivative Q j hx), ResidueStalks.Patch.coefficient,
    Presentation.Form.point_eq a (Q.poleDisplay hi) le_top hx.2]
  unfold φ
  rw [Function.comp_apply, (chosen bx j).left_inv hx.1]
  rfl

def branch : letI := bx.charted
    LocalBranch (H (q+1+1)) X (2*(q+1)) := by
  letI := bx.charted
  exact {
    c := chosen bx j
    hc := chart_mem bx j
    T := T Q j ∩ (denom Q j) ⁻¹' ({0} : Set ℂ)ᶜ
    openT := (denom_smooth Q j).continuousOn.isOpen_inter_preimage
      (openT Q j) isClosed_singleton.isOpen_compl
    target := fun _ h => h.1.1
    value := value hi Q j a
    smooth := by
      have hn : ContDiffOn ℝ ∞ (numerator hi Q j a) (T Q j) :=
        pullLocal_smooth _ _ (openT Q j) (smooth Q j) (fun _ h => (Q.poleDisplay hi).to_domain h.2)
      have hd : ContDiffOn ℝ ∞ (fun z => (denom Q j z)⁻¹) (T Q j ∩ (denom Q j) ⁻¹' ({0} : Set ℂ)ᶜ) :=
        ((denom_smooth Q j).mono Set.inter_subset_left).inv (fun _ h => h.2)
      exact hd.smul (hn.mono Set.inter_subset_left) }

theorem agrees :
    letI := bx.charted
    (branch hi Q j a).Agrees (branch hi R k a) := by
  let := bx.charted
  let := bx.real ∞
  intro z hz hx
  let x := (chosen bx j).symm z
  let e := τ bx j k
  have ht : z ∈ e.source := ⟨hz.1.1,hx.1⟩
  have hQ : z ∈ T Q j := hz.1
  have hR : e z ∈ T R k := hx.2.1
  have hg : (chosen bx k).symm (e z) = x := (chosen bx k).left_inv hx.1
  have ha : x ∈ Q.U := hQ.2
  have hb : x ∈ R.U := Set.mem_of_eq_of_mem hg.symm hR.2
  have hn : numerator hi Q j a z =
      (Q.poleDisplay hi).coefficient (R.poleDisplay hi) 0 0 x •
        FormPullback.pullback e (numerator hi R k a) z :=
    pullLocal_change (V := HolBundle.Presentation.Dual.bundle (idealBundle hi bx by').data)
      _ a (poleD hi Q) (poleD hi R) ha hb (diff Q j hQ) (diff R k hR)
      (diff_τ bx j k ht) rfl (change_germ Q R j k hQ ht)
  have hden : (Q.poleDisplay hi).coefficient (R.poleDisplay hi) 0 0 x *
      denom R k (e z) = denom Q j z := by
    rw [denom, Function.comp_apply, hg]
    exact equation_change hi Q R ha hb
  have hc : (denom Q j z)⁻¹ * (Q.poleDisplay hi).coefficient (R.poleDisplay hi) 0 0 x =
      (denom R k (e z))⁻¹ := by
    have h₁ : denom Q j z ≠ 0 := hz.2
    have h₂ : denom R k (e z) ≠ 0 := hx.2.2
    apply mul_right_cancel₀ h₂
    rw [mul_assoc,hden,inv_mul_cancel₀ h₁,inv_mul_cancel₀ h₂]
  change value hi Q j a z = (value hi R k a (e z)).compContinuousLinearMap (fderiv ℝ e z)
  rw [value,hn,smul_smul,hc]
  rfl

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.dual_normal
#print axioms KT3.SerreRestriction.PoleChart.dual_change
#print axioms KT3.SerreRestriction.PoleChart.equation_change
#print axioms KT3.SerreRestriction.PoleChart.value_eq
#print axioms KT3.SerreRestriction.PoleChart.branch
#print axioms KT3.SerreRestriction.PoleChart.agrees
