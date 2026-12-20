import TubeFrame
import RegularizedTube

/-!
# Local tube data in parallel frames

The transition multiplier is fixed at one point of a connected overlap.
A holomorphic local expression for q and the top-degree expression for Ξ
give the required vanishing of dq ∧ Ξ in arbitrary real coordinates.
-/
namespace KT3
open Filter Topology Set Step2Flat
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} {α : E → Form E 1}

/-- A maximal holomorphic degree expression in the adapted chart. -/
def FullDegree (z : List (Form E 1)) (u : Form E p) : Prop :=
  ∃ (m : ℕ) (γ : Form E m) (e : m + z.length = p), (e ▸ topWedge z γ) = u

theorem FullDegree.top {z : List (Form E 1)} {u : Form E p} (h : FullDegree z u) :
    TopDegree z u := by
  obtain ⟨m,γ,e,rfl⟩ := h
  subst p
  exact topWedge_degree z γ

/-- A smooth numerator after multiplication by a local defining function. -/
structure PoleNumerator (U V : Set E) (w : E → ℂ) (Ξ : E → Form E p) where
  N : E → Form E p
  smooth : ContDiffOn ℝ ∞ N U
  simple : ∀ y ∈ V, w y • Ξ y = N y

def PoleNumerator.of_log {U V : Set E} {w : E → ℂ} {γ : E → Form E p}
    {Ξ : E → Form E (p+1)} (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hg : ContDiffOn ℝ ∞ γ U) (hne : ∀ y ∈ V, w y ≠ 0)
    (he : ∀ y ∈ V, Ξ y = (w y)⁻¹ • left (dc w y) (γ y)) : PoleNumerator U V w Ξ :=
  let h := simple_pole_numerator ho hw hg hne he
  ⟨fun y => left (dc w y) (γ y),h.1,h.2⟩

structure ParallelPatch (α : E → Form E 1) (p : ℕ) where
  J : Type
  s : Finset J
  k : J
  U : Set E
  V : Set E
  ho : IsOpen U
  conn : IsPreconnected U
  hv : IsOpen V
  sub : V ⊆ U
  dense : U ⊆ closure V
  χ : J → E → ℝ
  weight : ∀ j ∈ s, ContDiffOn ℝ ∞ (χ j) U
  partition : ∀ y ∈ V, ∑ j ∈ s, χ j y = 1
  β : E → Form E 1
  Ξ : E → Form E p
  smoothΞ : ContDiffOn ℝ ∞ Ξ V
  closedΞ : ∀ y ∈ V, covariant β Ξ y = 0
  n : ℕ
  z : E → Fin n → ℂ
  smoothz : ContDiffOn ℝ ∞ z U
  maximal : ∀ y ∈ V, FullDegree (List.ofFn (chartOne (fderiv ℝ z y))) (Ξ y)
  q : J → E → ℂ
  hol : ∀ j ∈ s, ∀ y ∈ V, ∃ Q : (Fin n → ℂ) → ℂ, AnalyticAt ℂ Q (z y) ∧
    q j =ᶠ[𝓝 y] Q ∘ z
  frame : J → TubeFrame U α β
  τ : J → ℂ
  atPoint : ∀ j ∈ s, ∃ x ∈ U, (frame k).ε x = τ j * (frame j).ε x
  w : J → E → ℂ
  r : J → E → ℂ
  smoothr : ∀ j ∈ s, ContDiffOn ℝ ∞ (r j) U
  quotient : ∀ j ∈ s, ∀ y ∈ V, τ j * q k y - q j y = w j y * r j y
  pole : ∀ j, PoleNumerator U V (w j) Ξ

namespace ParallelPatch
variable (P : ParallelPatch α p)

theorem q_smooth (j : P.J) (hj : j ∈ P.s) : ContDiffOn ℝ ∞ (P.q j) P.V := by
  intro y hy
  obtain ⟨Q,hQ,h⟩ := P.hol j hj y hy
  have he := P.smoothz.contDiffAt (P.ho.mem_nhds (P.sub hy))
  exact (((hQ.contDiffAt.restrict_scalars ℝ).comp y he).congr_of_eventuallyEq h).contDiffWithinAt

def toRegularized : RegularizedPatch α p where
  J := P.J
  s := P.s
  k := P.k
  U := P.U
  V := P.V
  ho := P.ho
  hv := P.hv
  sub := P.sub
  dense := P.dense
  smooth := (P.frame P.k).smooth_α P.ho
  flat := fun _ hy => (P.frame P.k).flat P.ho (P.sub hy)
  χ := P.χ
  weight := P.weight
  partition := P.partition
  β := P.β
  Ξ := P.Ξ
  z := fun y => List.ofFn (chartOne (fderiv ℝ P.z y))
  smoothΞ := P.smoothΞ
  closedΞ := P.closedΞ
  top := fun y hy => (P.maximal y hy).top
  q := P.q
  ε := fun j => (P.frame j).ε
  τ := fun j _ => P.τ j
  w := P.w
  r := P.r
  N := fun j => (P.pole j).N
  smoothq := P.q_smooth
  hol := by
    intro j hj y hy
    obtain ⟨Q,hQ,h⟩ := P.hol j hj y hy
    exact dc_mem_chart ((P.smoothz.contDiffAt (P.ho.mem_nhds (P.sub hy))).differentiableAt
      (by simp)) hQ.differentiableAt h
  smoothε := fun j _ => (P.frame j).smooth_ε
  frame := fun j _ _ hy => (P.frame j).frame P.ho (P.sub hy)
  transition := by
    intro j hj y hy
    obtain ⟨x,hx,ht⟩ := P.atPoint j hj
    exact (P.frame j).transition (P.frame P.k) P.ho P.conn hx ht y (P.sub hy)
  smoothr := P.smoothr
  quotient := P.quotient
  smoothN := fun j _ => (P.pole j).smooth
  simple := fun j _ => (P.pole j).simple

end ParallelPatch

open TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped Manifold
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

/-- The closed tube is covered by local parallel-frame patches. The germ
of A is needed only at boundary points. -/
structure ParallelTube (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (b : ℕ → H) where
  F : TubeAmbient
  a : ℕ → TubeTest F.C F.K F.n
  s : ℕ → TubeTest F.C F.K (F.n+1)
  ξ : TubeTest F.C F.K F.n
  α : H →ₗ[ℝ] Section (E := F.E) (M := F.M) 1
  smooth : ∀ v j, ContDiffOn ℝ ∞ (coordinate (F.C.chart j) (α v)) (F.C.chart j).target
  patches : ∀ᶠ i in atTop, ∀ x ∈ F.Ω, ∃ (j : F.C.Index) (y : F.E),
    (F.C.chart j).symm y = x ∧ ∃ P : ParallelPatch (coordinate (F.C.chart j) (α (b i))) F.n,
      P.U ⊆ (F.C.chart j).target ∧ y ∈ P.U ∧
      EqOn (coordinate (F.C.chart j) (scalarForm F.C (s i).val)) P.toRegularized.B P.V ∧
      (x ∈ F.D.boundary → y ∈ P.V ∧ coordinate (F.C.chart j) (scalarForm F.C (a i).val)
        =ᶠ[𝓝 y] P.toRegularized.toPartition.total)

def ParallelTube.toRegularized {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b : ℕ → H} (T : ParallelTube H b) : RegularizedTube H b where
  F := T.F
  a := T.a
  s := T.s
  ξ := T.ξ
  α := T.α
  smooth := T.smooth
  collar := by
    filter_upwards [T.patches] with i hi
    intro x hx
    obtain ⟨j,y,e,P,hU,hy,hB,hA⟩ := hi x (T.F.D.boundary_subset hx)
    exact ⟨j,y,hU hy,e,P.toRegularized,hU,hB,hA hx⟩
  interior := by
    filter_upwards [T.patches] with i hi
    intro x hx
    obtain ⟨j,y,e,P,hU,hy,hB,_⟩ := hi x hx
    exact ⟨j,y,hU hy,e,P.toRegularized,hU,hB,hy⟩

end
end KT3
#print axioms KT3.FullDegree.top
#print axioms KT3.PoleNumerator.of_log
#print axioms KT3.ParallelPatch.q_smooth
#print axioms KT3.ParallelPatch.toRegularized
#print axioms KT3.ParallelTube.toRegularized
