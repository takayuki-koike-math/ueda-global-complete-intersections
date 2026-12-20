import RegularizedGluing
import ParallelRestrict
import ANNS.ChapterI.EmbeddedBoundaryIntrinsic

/-! # Actual tests for a closed tube -/
namespace KT3.SerreTube
open Set Step2Flat
open Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5000

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


section


variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M) {p : ℕ}


theorem cutoff_branches {I : Type*} (B : I → LocalBranch E M p) (j : I → C.Index)
    (hc : ∀ r, (B r).c = C.chart (j r)) (hg : ∀ r s, (B r).Agrees (B s))
    {Ω : Set M} (hΩ : IsClosed Ω) (hs : ∀ x ∈ Ω, ∃ r, (B r).At x) :
    ∃ ξ : TubeTest C K p, ∀ r y, y ∈ (B r).T → (B r).c.symm y ∈ Ω →
      coordinate (B r).c (scalarForm C ξ.val) =ᶠ[𝓝 y] (B r).value := by
  let U := { x : M | ∃ r, (B r).At x }
  have hu : IsOpen U := by
    rw [show U = ⋃ r, {x : M | (B r).At x} by ext; simp [U]]
    exact isOpen_iUnion fun r =>
      (B r).c.continuousOn.isOpen_inter_preimage (B r).c.open_source (B r).openT
  obtain ⟨ξ,hgerm⟩ := cutoff_extension C K hΩ hu (show Ω ⊆ U from fun x hx => hs x hx)
    (LocalBranch.glue B)
    (fun i _ hy hx => LocalBranch.smooth_glue B hg _ (C.modelCover.chart_smooth i) hy hx)
  refine ⟨ξ,?_⟩
  intro r y hy hx
  refine EventuallyEq.trans ?_ (LocalBranch.germ B hg r hy)
  have ht := (B r).target hy
  rw [hc r] at hx ht ⊢
  exact hgerm _ _ ht hx

end

variable (F : TubeAmbient) (α : Section (E := F.E) (M := F.M) 1) (Z : Set F.M)

def OnTube (a : TubeTest F.C F.K F.n) (s : TubeTest F.C F.K (F.n+1)) : Prop :=
  ∀ x ∈ F.Ω, ∃ (j : F.C.Index) (y : F.E),
    (F.C.chart j).symm y = x ∧ ∃ P : ParallelPatch (coordinate (F.C.chart j) α) F.n,
      P.U ⊆ (F.C.chart j).target ∧ y ∈ P.U ∧
      EqOn (coordinate (F.C.chart j) (scalarForm F.C s.val)) P.toRegularized.B P.V ∧
      (x ∈ F.D.boundary → y ∈ P.V ∧ coordinate (F.C.chart j) (scalarForm F.C a.val)
        =ᶠ[𝓝 y] P.toRegularized.toPartition.total)

structure LaurentCover where
  I : Type 1
  L : I → Piece F.C α Z F.n
  covers : ∀ x ∈ F.Ω, ∃ r, (L r).B.At x
  agrees : ∀ r s, (L r).A.Agrees (L s).A

namespace LaurentCover
variable {F α Z} [CompactSpace F.M] (D : LaurentCover F α Z)

/-- A records the whole germ at each boundary point, B at each point of Ω.
These formulas remain available for estimates in the original charts. -/
def Reads (a : TubeTest F.C F.K F.n) (s : TubeTest F.C F.K (F.n+1)) : Prop :=
  OnTube F α a s ∧
  (∀ r y, y ∈ (D.L r).P.V → (D.L r).A.c.symm y ∈ F.D.boundary →
    coordinate (D.L r).A.c (scalarForm F.C a.val) =ᶠ[𝓝 y] (D.L r).P.A) ∧
  (∀ r y, y ∈ (D.L r).P.U → (D.L r).B.c.symm y ∈ F.Ω →
    coordinate (D.L r).B.c (scalarForm F.C s.val) =ᶠ[𝓝 y] (D.L r).P.B)

theorem realize (hz : ∀ x ∈ F.D.boundary, x ∉ Z) :
    ∃ a s, D.Reads a s := by
  have hreg (x) (hx : x ∈ F.D.boundary) (r : D.I) (h : (D.L r).B.At x) :
      (D.L r).A.At x := by
    refine ⟨h.1,((D.L r).regular _ h.2).mpr ?_⟩
    change (D.L r).B.c.symm ((D.L r).B.c x) ∉ Z
    rw [(D.L r).B.c.left_inv h.1]
    exact hz x hx
  obtain ⟨a,ha⟩ := cutoff_branches F.C F.K (fun r => (D.L r).A)
    (fun r => (D.L r).j) (fun _ => rfl) D.agrees F.D.boundary_closed (by
      intro x hx
      obtain ⟨r,hr⟩ := D.covers x (F.D.boundary_subset hx)
      exact ⟨r,hreg x hx r hr⟩)
  obtain ⟨s,hs⟩ := cutoff_branches F.C F.K (fun r => (D.L r).B)
    (fun r => (D.L r).j) (fun _ => rfl)
    (fun r k => (D.L r).B_agrees (D.L k) (D.agrees r k)) F.D.closed D.covers
  refine ⟨a,s,?_,ha,hs⟩
  intro x hx
  obtain ⟨r,hr⟩ := D.covers x hx
  let L := D.L r
  let y := L.B.c x
  have he : L.B.c.symm y = x := L.B.c.left_inv hr.1
  have hy : y ∈ L.P.U := hr.2
  have eq := hs r y hy (he.symm ▸ hx : L.B.c.symm y ∈ F.Ω)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (L.P.ho.mem_nhds hy) eq)
  have hsU : Metric.ball y δ ⊆ L.P.U := hsub.trans inter_subset_left
  have hball : y ∈ Metric.ball y δ := Metric.mem_ball_self hδ
  let R := L.P.toParallel.restrict Metric.isOpen_ball
    (convex_ball y δ).isPreconnected hsU ⟨y,hball⟩
  refine ⟨L.j,y,he,R,hsU.trans L.target,hball,?_,?_⟩
  · intro z hz'
    change _ = L.P.toParallel.toRegularized.B z
    rw [L.P.B_eq]
    exact (hsub hz'.2).2
  · intro h
    have hv : y ∈ L.P.V := (hreg x h r hr).2
    refine ⟨⟨hv,hball⟩,?_⟩
    change _ =ᶠ[𝓝 y] L.P.toParallel.toRegularized.toPartition.total
    rw [L.P.total_eq]
    exact ha r y hv (he.symm ▸ h : L.B.c.symm y ∈ F.D.boundary)

end LaurentCover
end
end KT3.SerreTube
#print axioms KT3.SerreTube.cutoff_branches
#print axioms KT3.SerreTube.LaurentCover.realize
