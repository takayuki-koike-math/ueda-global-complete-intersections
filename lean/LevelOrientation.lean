module

public import LevelBox

/-! # Oriented Stokes atlases constructed from full-dimensional boxes -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.EmbeddedBoundary
open BoxFormStokes
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {x : M}


structure PositiveAtlas (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) where
  ref : M → Box E M n
  mem : ∀ p, p ∈ (ref p).e.source
  pos : ∀ p q y, y ∈ (ref p).e.source → y ∈ (ref q).e.source →
    0 < (ref p).jac (ref q) y

/-- A defining function has a local half-space coordinate exactly at its zeros. -/
structure LevelChart (R : PositiveAtlas E M n) (u : M → ℝ) (x : M) where
  a : Box E M n
  mem : x ∈ a.e.source
  sub : a.e.source ⊆ (R.ref x).e.source
  sign : ℝ
  unit : |sign| = 1
  positive : ∀ y ∈ a.e.source, 0 < sign * a.jac (R.ref x) y
  side : ∀ y ∈ a.e.source, 0 ≤ u y ↔ 0 ≤ a.e y 0
  levels : ∀ y ∈ a.e.source, u y = 0 ↔ a.e y 0 = 0
  height : ∀ y ∈ a.e.source, u y = 0 → (fun z => a.e z 0) =ᶠ[𝓝 y] u

namespace LevelChart
variable {R : PositiveAtlas E M n} {u : M → ℝ} {p : M}

def patch (P : LevelChart R u x) : Patch E {y | 0 ≤ u y} n where
  ambient := P.a.e.source
  domain := P.a.e.target
  open_ambient := P.a.e.open_source
  open_domain := P.a.e.open_target
  param := P.a.e.symm
  coord := P.a.e
  smooth := P.a.inv
  inverse_smooth := P.a.fwd
  maps := by
    intro z hz
    have hy := P.a.e.map_target hz.1
    exact ⟨(P.side _ hy).mpr (by rw [P.a.e.right_inv hz.1]; exact hz.2),hy⟩
  inverse_maps := fun y hy => ⟨P.a.e.map_source hy.2,(P.side y hy.2).mp hy.1⟩
  param_coord := fun _ h => P.a.e.left_inv h.2
  coord_param := fun _ h => P.a.e.right_inv h.1
  sign := P.sign
  unit_sign := P.unit

theorem orientation {y : M} (P : LevelChart R u x) (Q : LevelChart R u p)
    (hP : y ∈ P.a.e.source) (hQ : y ∈ Q.a.e.source) :
    P.sign * P.a.jac Q.a y = |P.a.jac Q.a y| * Q.sign := by
  have h := (P.a.jac_comp Q.a (R.ref p) hP hQ (Q.sub hQ)).symm.trans
    (P.a.jac_comp (R.ref x) (R.ref p) hP (P.sub hP) (Q.sub hQ))
  have hn : 0 < P.sign * P.a.jac Q.a y * Q.a.jac (R.ref p) y := by
    rw [mul_assoc,mul_comm (P.a.jac Q.a y),h,mul_left_comm]
    exact mul_pos (R.pos x p y (P.sub hP) (Q.sub hQ)) (P.positive y hP)
  have hv : 0 < P.sign * P.a.jac Q.a y * Q.sign :=
    pos_of_mul_pos_left (by
      convert mul_pos hn (Q.positive y hQ) using 1; ring) (sq_nonneg (Q.a.jac (R.ref p) y))
  have hs := abs_of_pos hv
  rw [abs_mul,abs_mul,P.unit,Q.unit,one_mul,mul_one] at hs
  rw [hs,mul_assoc,← sq,← sq_abs,Q.unit,one_pow,mul_one]

theorem agrees (P : LevelChart R u x) (Q : LevelChart R u p) :
    P.patch.Agrees Q.patch := by
  intro z hz
  have ht : z ∈ P.a.e.target := hz.1.1
  have ho := orientation P Q (P.a.e.map_target ht) hz.2
  unfold Box.jac at ho
  rw [P.a.e.right_inv ht] at ho
  exact ho

end LevelChart

def PositiveAtlas.level (R : PositiveAtlas E M n) {u : M → ℝ}
    (hu : Continuous u) (C : ∀ x, LevelChart R u x) :
    Atlas E {y | 0 ≤ u y} n M where
  closed := isClosed_le continuous_const hu
  patch := fun x => (C x).patch
  covers := fun x => ⟨x,(C x).mem⟩
  oriented := fun x y => (C x).agrees (C y)

end ANNS.EmbeddedBoundary
#print axioms ANNS.EmbeddedBoundary.LevelChart.agrees
#print axioms ANNS.EmbeddedBoundary.PositiveAtlas.level
