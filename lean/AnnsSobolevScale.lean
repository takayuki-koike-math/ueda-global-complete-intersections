import ANNS.ChapterI.EllipticRegularity
import ANNS.ChapterI.SobolevFrechetInclusion
import ANNS.ChapterI.FrechetOpenMapping

/-!
# The topology of the Sobolev scale in Step 1

The simultaneous image of the smooth sections in all Hilbert completions
of order ≥ 2 is closed. For a converging sequence of such sections,
multiplication by an arbitrary null scalar sequence gives vanishing
coordinate jets of every order. The finite-difference reconstruction of
ANNS I.8 therefore supplies a smooth section at the limit.
-/
namespace KT3.AnnsElliptic
open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover
open ANNS.EllipticLocal
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {n r : ℕ}

private theorem difference_vanishes {F : ℕ → Chart n → ℂ}
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (h0 : ∀ k, LocalJets univ k F) (w : List (Fin n)) (k : ℕ) :
    LocalJets univ k (quotients w F) := by
  induction w generalizing k with
  | nil => exact h0 k
  | cons i w ih =>
    exact LocalJets.difference isOpen_univ i (quotients_smooth hF w) (ih (k+1))
      (Nat.lt_succ_self k)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))

def diagonal (x : C.compatible) (k : ℕ) : C.SobolevSpace P (k+2) :=
  C.sobolevInclusion P (k+2) x

private theorem controlled {s : ℕ → C.compatible} {u : ∀ k : ℕ, C.SobolevSpace P (k+2)}
    (hs : Tendsto (fun t => diagonal C P (s t)) atTop (𝓝 u)) (i : P.Index) (a : Fin r) :
    ControlledDifferences (fun t => C.sobolevCoordinate P (s t) i a) := by
  intro σ hσ w
  let F := fun t => C.sobolevCoordinate P (σ t • s t) i a
  have he : (fun t x => σ t * C.sobolevCoordinate P (s t) i a x) = F := by
    funext t x
    exact congrArg (fun v => v.val.val x) ((C.sobolevCoordinateLM P i a).map_smul (σ t) (s t)).symm
  dsimp only
  rw [he]
  have h0 (k : ℕ) : LocalJets univ k F := by
    have ht : Tendsto (fun t => C.sobolevInclusion P (k+2) (s t)) atTop (𝓝 (u k)) :=
      tendsto_pi_nhds.mp hs k
    have hz : Tendsto (fun t => C.sobolevInclusion P (k+2) (σ t • s t)) atTop (𝓝 0) := by
      simpa only [map_smul, show (0 : ℂ) • u k = 0 from _root_.zero_smul ℂ (u k)] using hσ.smul ht
    intro K _ _
    exact (C.sobolev_null_words P hz i a univ K).lower (Nat.le_add_right k 2)
  have hF (t : ℕ) : ContDiff ℝ ∞ (F t) := C.sobolevCoordinate_smooth P _ i a
  obtain ⟨L,hl,hL,hz⟩ := quotients_supported (F := F) isOpen_univ (subset_univ _)
    (C.sobolevCarrier_compact P i) (fun t => C.sobolev_coordinate_support P _ i a) w
  exact (difference_vanishes hF h0 w 0 L hl hL).value.extend hz

variable [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem diagonal_closed : IsClosed (Set.range (diagonal C P)) := by
  apply IsSeqClosed.isClosed
  intro f u hf hu
  choose s hs using hf
  have he : (fun t => diagonal C P (s t)) = f := funext hs
  rw [← he] at hu
  have ht (k : ℕ) : Tendsto (fun t => C.sobolevInclusion P (k+2) (s t)) atTop (𝓝 (u k)) :=
    tendsto_pi_nhds.mp hu k
  obtain ⟨g,hg⟩ := C.smooth_of_coordinate_differences P (ht 0) (controlled C P hu)
  refine ⟨g,?_⟩
  funext k
  have hle : 0+2 ≤ k+2 := by omega
  apply C.sobolevLower_injective P hle
  change C.sobolevLower P hle (C.sobolevInclusion P (k+2) g) = _
  rw [C.sobolevLower_inclusion, hg]
  have h := ((C.sobolevLower P hle).continuous.tendsto _).comp (ht k)
  simp only [Function.comp_def, sobolevLower_inclusion] at h
  exact tendsto_nhds_unique (ht 0) h

private theorem inducing_of_closed_injective
    {F G : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [CompleteSpace F] [FirstCountableTopology F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [IsUniformAddGroup G]
    [ContinuousSMul ℝ G] [T2Space G] [CompleteSpace G] [FirstCountableTopology G]
    (g : F →L[ℝ] G) (hi : Injective g) (hc : IsClosed (Set.range g)) :
    IsInducing g := by
  let : CompleteSpace g.range := hc.isComplete.completeSpace_coe
  let : IsUniformAddGroup g.range := g.range.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology g.range :=
    IsInducing.firstCountableTopology (f := g.range.subtype) .subtypeVal
  let e := Equiv.ofBijective g.rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h),g.surjective_rangeRestrict⟩
  let h : F ≃ₜ g.range := e.toHomeomorphOfContinuousOpen g.rangeRestrict.continuous
    (FrechetOpen.isOpenMap_frechet g.rangeRestrict g.surjective_rangeRestrict)
  exact (IsInducing.subtypeVal (t := (g.range : Set G))).comp h.isInducing

private theorem inducing_of_closed_diagonal
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [CompleteSpace F] [FirstCountableTopology F]
    {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    [∀ k, CompleteSpace (G k)]
    (L : ∀ k, F →L[ℝ] G k) (hi : Injective (L 0))
    (hc : IsClosed (Set.range (fun x k => L k x))) :
    IsInducing (fun x k => L k x) :=
  inducing_of_closed_injective (ContinuousLinearMap.pi L)
    (fun _ _ h => hi (congrFun h 0)) hc

/-- The smooth topology agrees with the topology induced by all the
Sobolev inclusions of orders k+2. -/
theorem inducing : IsInducing (diagonal C P) := by
  exact @inducing_of_closed_diagonal C.compatible _ _ _ _ _ _ _ _
    (fun k => C.SobolevSpace P (k+2)) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun k => (C.sobolevInclusionCLM P (k+2)).restrictScalars ℝ)
    (C.sobolevInclusion_injective P (0+2)) (diagonal_closed C P)
end
end KT3.AnnsElliptic

#print axioms KT3.AnnsElliptic.diagonal_closed
#print axioms KT3.AnnsElliptic.inducing
