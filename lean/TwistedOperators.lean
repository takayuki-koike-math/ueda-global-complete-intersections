import TwistedDolbeault
import TwistedSymbols
import ANNS.ChapterI.IntrinsicEllipticCharts

/-! # Global twisted differential operators on the ANNS bundle

The input is a local description of each of the two arrows and its
weighted adjoint. All second-order expressions and symbols, including
their identification on real covectors, are deduced below.
-/
namespace KT3
open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover
open ANNS.EllipticLocal ANNS.Hodge ANNS.CoordinatePDE
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

variable {E Z V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup V] [Module ℂ V] {D : DolbeaultComplex E C.compatible Z}
    (A : FlatTwist D V)

/-- Local formulae for adjacent first-order maps. The order-zero wedge
is isolated from the base differential. -/
structure TwistedFrames where
  p : ℕ
  t : ℕ
  model : ∀ j, FlatLocal.Model V (C.chart j).target p r t
  prev : C.Index → E →ₗ[ℂ] (Fin n → ℝ) → Fin p → ℂ
  next : C.Index → Z →ₗ[ℂ] (Fin n → ℝ) → Fin t → ℂ
  d : ∀ u j, EqOn (C.coordinateValue (D.d u) j)
    ((model j).d.base.act (prev j u)) (C.chart j).target
  δ : ∀ u j, EqOn (next j (D.δ u))
    ((model j).δ.base.act (C.coordinateValue u j)) (C.chart j).target
  w : ∀ a u j y, y ∈ (C.chart j).target → ∀ i,
    C.coordinateValue (A.w a u) j y i = ∑ k, (model j).d.wedge a y i k * prev j u y k
  v : ∀ a u j y, y ∈ (C.chart j).target → ∀ i,
    next j (A.v a u) y i = ∑ k, (model j).δ.wedge a y i k * C.coordinateValue u j y k
  dStar : ∀ a u j, EqOn (prev j ((A.twisted a).dStar u))
    (((model j).d.starOp (model j).prev (model j).mid a).act (C.coordinateValue u j))
      (C.chart j).target
  δStar : ∀ a u j, EqOn (C.coordinateValue ((A.twisted a).δStar u) j)
    (((model j).δ.starOp (model j).mid (model j).next a).act (next j u))
      (C.chart j).target

namespace TwistedFrames
variable {C A} (R : TwistedFrames C A)

theorem read_d (a : V) (u : E) (j : C.Index) :
    EqOn (C.coordinateValue ((A.twisted a).d u) j)
      (((R.model j).d.op a).act (R.prev j u)) (C.chart j).target := by
  intro y hy
  funext i
  rw [FlatLocal.Pencil.op_act,← R.w a u j y hy i,← R.d u j hy]
  rfl

theorem read_δ (a : V) (u : C.compatible) (j : C.Index) :
    EqOn (R.next j ((A.twisted a).δ u))
      (((R.model j).δ.op a).act (C.coordinateValue u j)) (C.chart j).target := by
  intro y hy
  funext i
  rw [FlatLocal.Pencil.op_act,← R.v a u j y hy i,← R.δ u j hy]
  change R.next j (D.δ u - A.v a u) y i = _
  rw [map_sub]
  rfl

theorem read_mixed (a b : V) (u : C.compatible) (j : C.Index) :
    EqOn (C.coordinateValue (A.mixed a b u) j)
      (((R.model j).matrix a b).act (C.coordinateValue u j)) (C.chart j).target := by
  let M := R.model j
  have hU := (C.chart j).open_target
  have hv := C.coordinateValue_smooth u j
  have h₁ := (R.read_d a ((A.twisted b).dStar u) j).trans
    (((M.d.op a).locality hU (R.dStar b u j)).trans
      (System.comp_act hU (M.d.op_smooth a) (M.d.star_smooth M.prev M.mid hU b) hv).symm)
  have h₂ := (R.δStar b ((A.twisted a).δ u) j).trans
    (((M.δ.starOp M.mid M.next b).locality hU (R.read_δ a u j)).trans
      (System.comp_act hU (M.δ.star_smooth M.mid M.next hU b) (M.δ.op_smooth a) hv).symm)
  intro y hy
  rw [FlatLocal.Model.matrix, System.plus_act]
  exact congrArg₂ (· + ·) (h₁ hy) (h₂ hy)

def pde (a b : V) : C.DifferentialOperator 2 where
  map := A.mixed a b
  coefficients j := (System.realizes (C.chart j).open_target
    ((R.model j).smooth (C.chart j).open_target a b)).choose
  smooth j := (System.realizes (C.chart j).open_target
    ((R.model j).smooth (C.chart j).open_target a b)).choose_spec.1
  expression u j _ hy := (R.read_mixed a b u j hy).trans
    ((System.realizes (C.chart j).open_target ((R.model j).smooth (C.chart j).open_target a b)
      ).choose_spec.2.1 _ (C.coordinateValue_smooth u j) hy).symm

theorem pde_map (a : V) (s : C.compatible) :
    (R.pde a a).map s = (A.twisted a).laplacian s := rfl

theorem pde_symbol (a b : V) (j : C.Index) {y : Fin n → ℝ} (hy : y ∈ (C.chart j).target)
    (ξ : Fin n → ℝ) (u : Fin r → ℂ) :
    symbol ((R.pde a b).coefficients j) y (realCovector ξ) u =
      (R.model j).principal y ξ u :=
  ((System.realizes (C.chart j).open_target ((R.model j).smooth (C.chart j).open_target a b)
    ).choose_spec.2.2 y hy ξ u).trans ((R.model j).fixed_principal a b hy ξ u)

theorem symbol_bijective (a b : V) (j : C.Index) {y : Fin n → ℝ} (hy : y ∈ (C.chart j).target)
    (ξ : Fin n → ℝ) (hξ : ξ ≠ 0) :
    Bijective (symbol ((R.pde a b).coefficients j) y (realCovector ξ)) := by
  have hi : Injective (symbol ((R.pde a b).coefficients j) y (realCovector ξ)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    rw [R.pde_symbol a b j hy] at hu
    exact (R.model j).principal_kernel hy hξ u hu
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

omit [∀ x, NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
private theorem real_tuple (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (j : C.Index) {x : X} (hx : x ∈ (C.chart j).source)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧
      C.covectorCoordinates j x (Complex.ofRealCLM.comp ξ) = realCovector u := by
  let e := ChartTangentMaps.inverseTangentEquiv (C.chart j) (C.chart_smooth j)
    ((C.chart j).map_source hx)
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ξ.comp e.toContinuousLinearMap
  refine ⟨fun i => L (Pi.basisFun ℝ (Fin n) i),?_,rfl⟩
  intro h
  have hl : L.toLinearMap = 0 := (Pi.basisFun ℝ (Fin n)).ext (fun i => congrFun h i)
  apply hξ
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := e.surjective v
  exact LinearMap.congr_fun hl u

theorem elliptic (a b : V) : C.IsElliptic (R.pde a b) := by
  intro x ξ hξ
  let j := (C.covers x).choose
  have hx : x ∈ (C.chart j).source := (C.covers x).choose_spec
  obtain ⟨u,hu,he⟩ := real_tuple C j hx ξ hξ
  have hs := R.symbol_bijective a b j ((C.chart j).map_source hx) u hu
  let l := (C.trivialization j).symmₗ ℂ x
  let k := (C.trivialization j).linearMapAt ℂ x
  have h₁ : LeftInverse l k := (C.trivialization j).symmₗ_linearMapAt (C.source_subset j hx)
  have h₂ : LeftInverse k l := (C.trivialization j).linearMapAt_symmₗ (C.source_subset j hx)
  change Bijective (fun v => l (symbol ((R.pde a b).coefficients j) (C.chart j x)
    (C.covectorCoordinates j x (Complex.ofRealCLM.comp ξ)) (k v)))
  rw [he]
  exact (show Bijective l from ⟨h₂.injective,h₁.surjective⟩).comp
    (hs.comp (show Bijective k from ⟨h₁.injective,h₂.surjective⟩))

end TwistedFrames
end
end KT3

#print axioms KT3.TwistedFrames.pde_map
#print axioms KT3.TwistedFrames.pde_symbol
#print axioms KT3.TwistedFrames.elliptic
