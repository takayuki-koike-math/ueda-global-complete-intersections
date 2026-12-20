import FixedTube
import Step2Flat

/-! # Passing the local partition identities to the actual ANNS test forms -/
namespace KT3
open Filter Topology TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
open Step2Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

section
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
  (K : CompactExhaustion M) {p : ℕ}

private theorem transport_coord {q : ℕ} (e : p = q) (a : TubeTest C K p)
    (j : C.Index) (y : E) (v : Fin q → E) :
    coordinate (C.chart j) (scalarForm C ((congrArg (TubeTest C K) e).mp a).val) y v =
      coordinate (C.chart j) (scalarForm C a.val) y (v ∘ finCongr e) := by
  subst q
  rfl

theorem coordinate_wedgeOne (a : TubeTest C K p)
    (α : Section (E := E) (M := M) 1)
    (hα : ∀ j, ContDiffOn ℝ ∞ (coordinate (C.chart j) α) (C.chart j).target)
    (j : C.Index) (y : E) :
    coordinate (C.chart j) (scalarForm C (wedgeOne C K α hα a).val) y =
    Step2Flat.left (coordinate (C.chart j) α y)
      (coordinate (C.chart j) (scalarForm C a.val) y) := by
  ext v
  rw [left_apply]
  exact (transport_coord C K (Nat.add_comm 1 p) (testWedge C α hα K a) j y v).trans
    (by rw [testWedge_scalarForm,coordinate_sectionWedge])

theorem transport_covariant [T2Space M] [SigmaCompactSpace M] (a : TubeTest C K p)
    (α : Section (E := E) (M := M) 1)
    (hα : ∀ j, ContDiffOn ℝ ∞ (coordinate (C.chart j) α) (C.chart j).target)
    (s : Section (E := E) (M := M) (p+1))
    (j : C.Index) {y : E} (hy : y ∈ (C.chart j).target)
    (he : covariant (coordinate (C.chart j) α)
      (coordinate (C.chart j) (scalarForm C a.val)) y = coordinate (C.chart j) s y) :
    scalarForm C (testDCLM C K a).val ((C.chart j).symm y) +
      scalarForm C (wedgeOne C K α hα a).val ((C.chart j).symm y) =
      s ((C.chart j).symm y) := by
  have hd : coordinate (C.chart j) (scalarForm C (testDCLM C K a).val) y =
      extDeriv (coordinate (C.chart j) (scalarForm C a.val)) y :=
    smoothD_coordinate C a.val j hy
  rw [covariant_apply, ← hd, ← coordinate_wedgeOne C K a α hα j y] at he
  let e := ChartTangentMaps.inverseTangentEquiv (C.chart j) (C.modelCover.chart_smooth j) hy
  ext v
  have h := congrArg (fun t : Form E (p+1) => t (fun i => e.symm (v i))) he
  have heq : (fun i => ChartTangentMaps.inverseTangent (C.chart j) y (e.symm (v i))) = v :=
    funext (fun i => e.apply_symm_apply (v i))
  simp only [coordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply,Function.comp_def,heq] at h
  exact h

end

/-- On a collar of a boundary point the actual test primitive is given
by the partition sum. Around an interior point only the smooth test form
B is used. No extension of A across the divisor is required. -/
structure PartitionPatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℕ} (α : E → Form E 1) (B : E → Form E (p+1)) where
  J : Type
  s : Finset J
  χ : J → E → ℝ
  a : J → E → Form E p
  U : Set E
  V : Set E
  ho : IsOpen U
  hv : IsOpen V
  sub : V ⊆ U
  dense : U ⊆ closure V
  smooth : ContDiffOn ℝ ∞ α U
  flat : ∀ y ∈ V, extDeriv α y = 0
  partition : ∀ y ∈ V, ∑ j ∈ s, χ j y = 1
  weight : ∀ j ∈ s, ContDiffOn ℝ ∞ (χ j) V
  summand : ∀ j ∈ s, ContDiffOn ℝ ∞ (a j) V
  closed : ∀ y ∈ V, ∀ j ∈ s, covariant α (a j) y = 0
  extended : ContDiffOn ℝ ∞ B U
  formula : ∀ y ∈ V, ∃ b : Form E p, B y =
    ∑ j ∈ s, ExteriorSymbol.wedge (fderiv ℝ (χ j) y) (a j y - b)

namespace PartitionPatch
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} {α : E → Form E 1} {B : E → Form E (p+1)} (P : PartitionPatch α B)
def total (y : E) := ∑ j ∈ P.s, P.χ j y • P.a j y
theorem closed_B : ∀ y ∈ P.U, covariant α B y = 0 :=
  partition_closed_extension P.s P.χ P.a P.ho P.hv P.sub P.dense P.smooth
    P.flat P.weight P.summand P.partition P.closed P.extended P.formula

theorem derivative_A {A : E → Form E p} {y : E} (hy : y ∈ P.V)
    (he : A =ᶠ[𝓝 y] P.total) : covariant α A y = B y := by
  obtain ⟨b,hb⟩ := P.formula y hy
  have hm := P.hv.mem_nhds hy
  rw [covariant_apply,he.extDeriv_eq,he.eq_of_nhds,hb]
  exact covariant_partition P.s P.χ P.a
    (fun j hj => ((P.weight j hj).contDiffAt hm).differentiableAt (by simp))
    (fun j hj => ((P.summand j hj).contDiffAt hm).differentiableAt (by simp))
    (P.hv.eventually_mem hy |>.mono P.partition) (P.closed y hy) b

end PartitionPatch

/-- Data on the adapted charts of an ANNS embedded domain. The two
pointwise twisted differential equations are conclusions. -/
structure ChartTube (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (b : ℕ → H) where
  F : TubeAmbient
  a : ℕ → TubeTest F.C F.K F.n
  s : ℕ → TubeTest F.C F.K (F.n+1)
  ξ : TubeTest F.C F.K F.n
  α : H →ₗ[ℝ] Section (E := F.E) (M := F.M) 1
  smooth : ∀ v j, ContDiffOn ℝ ∞ (coordinate (F.C.chart j) (α v)) (F.C.chart j).target
  collar : ∀ᶠ i in atTop, ∀ x ∈ F.D.boundary, ∃ (j : F.C.Index) (y : F.E),
    y ∈ (F.C.chart j).target ∧ (F.C.chart j).symm y = x ∧
    ∃ P : PartitionPatch (coordinate (F.C.chart j) (α (b i)))
        (coordinate (F.C.chart j) (scalarForm F.C (s i).val)),
      y ∈ P.V ∧ coordinate (F.C.chart j) (scalarForm F.C (a i).val) =ᶠ[𝓝 y] P.total
  interior : ∀ᶠ i in atTop, ∀ x ∈ F.Ω, ∃ (j : F.C.Index) (y : F.E),
    y ∈ (F.C.chart j).target ∧ (F.C.chart j).symm y = x ∧
    ∃ P : PartitionPatch (coordinate (F.C.chart j) (α (b i)))
        (coordinate (F.C.chart j) (scalarForm F.C (s i).val)), y ∈ P.U

def ChartTube.toFixed {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b : ℕ → H} (T : ChartTube H b) : FixedTube H b where
  F := T.F
  a := T.a
  s := T.s
  ξ := T.ξ
  α := T.α
  smooth := T.smooth
  ha := by
    filter_upwards [T.collar] with i h
    intro x hx
    obtain ⟨j,y,hy,rfl,P,hv,hg⟩ := h x hx
    exact transport_covariant T.F.C T.F.K (T.a i) _ (T.smooth (b i)) _
      j hy (P.derivative_A hv hg)
  hs := by
    filter_upwards [T.interior] with i h
    intro x hx
    obtain ⟨j,y,hy,rfl,P,hv⟩ := h x hx
    apply transport_covariant T.F.C T.F.K (T.s i) _ (T.smooth (b i)) 0 j hy
    rw [P.closed_B y hv]
    ext v
    rfl


end
end KT3

#print axioms KT3.coordinate_wedgeOne
#print axioms KT3.transport_covariant
#print axioms KT3.PartitionPatch.closed_B
#print axioms KT3.PartitionPatch.derivative_A
#print axioms KT3.ChartTube.toFixed
