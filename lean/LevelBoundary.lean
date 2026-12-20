module

public import RegularLevel
public import ANNS.ChapterI.EmbeddedBoundaryIntrinsic

/-! # The boundary and coorientation of a regular superlevel set

On the zero locus the chamber is the nonnegative half-space, and
the defining function itself is the first coordinate near the face.
In particular the first coordinate vector points inward.
-/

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
    {u : M → ℝ}

namespace LevelChart
variable {R : PositiveAtlas E M n} (P : LevelChart R u x)
    {z : Model n} {y : M}

theorem pull_height (hz : z ∈ P.a.e.target) (h0 : z 0 = 0) :
    u ∘ P.a.e.symm =ᶠ[𝓝 z] (ContinuousLinearMap.proj 0 : Model n →L[ℝ] ℝ) := by
  have hy := P.a.e.map_target hz
  have h : u (P.a.e.symm z) = 0 := (P.levels _ hy).mpr (by rwa [P.a.e.right_inv hz])
  filter_upwards [(P.a.e.continuousAt_symm hz).eventually (P.height _ hy h),
    P.a.e.open_target.mem_nhds hz] with w hw hw'
  exact hw.symm.trans (congrFun (P.a.e.right_inv hw') 0)

theorem not_interior (hy : y ∈ P.a.e.source) (h0 : u y = 0) :
    y ∉ interior {p | 0 ≤ u p} := by
  intro h
  let z := P.a.e y
  have hz : z ∈ P.a.e.target := P.a.e.map_source hy
  have he : z 0 = 0 := (P.levels _ hy).mp h0
  have hs : {p | 0 ≤ u p} ∈ 𝓝 (P.a.e.symm z) := by
    rw [show P.a.e.symm z = y from P.a.e.left_inv hy]
    exact mem_interior_iff_mem_nhds.mp h
  let L : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hm : IsLocalMin L z := by
    filter_upwards [(P.a.e.continuousAt_symm hz).preimage_mem_nhds hs,
      P.pull_height hz he] with w hw hw'
    change L z ≤ L w
    rw [show L z = 0 from he,← show u (P.a.e.symm w) = L w from hw']
    exact hw
  have hn := hm.hasFDerivAt_eq_zero L.hasFDerivAt
  exact one_ne_zero (show (1 : ℝ) = 0 from
    DFunLike.congr_fun hn (fun _ => 1))

/-- Evaluating the conormal on a tangent vector in level coordinates. -/
theorem normal_derivative (hz : z ∈ P.a.e.target) (h0 : z 0 = 0) (v : Model n) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u (P.a.e.symm z)
      (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) P.a.e.symm z v) = v 0 := by
  have hy := P.a.e.map_target hz
  have h : u (P.a.e.symm z) = 0 := (P.levels _ hy).mpr (by rwa [P.a.e.right_inv hz])
  let L : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u (P.a.e.symm z) :=
    (L.contDiff.contMDiff.contMDiffAt.comp _
      (P.a.fwd.contMDiffAt (P.a.e.open_source.mem_nhds hy))).congr_of_eventuallyEq
        (P.height _ hy h).symm
  have hi := P.a.inv.contMDiffAt (P.a.e.open_target.mem_nhds hz)
  have hc := mfderiv_comp z (hs.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,(P.pull_height hz h0).fderiv_eq,ContinuousLinearMap.fderiv] at hc
  exact DFunLike.congr_fun hc.symm v

theorem inward_outward (hz : z ∈ P.a.e.target) (h0 : z 0 = 0) :
    let du := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u (P.a.e.symm z)
    let ν := mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,E) P.a.e.symm z (Pi.single 0 1)
    du ν = 1 ∧ du (-ν) = -1 := by
  intro du ν
  have h : du ν = 1 := (P.normal_derivative hz h0 (Pi.single 0 1)).trans (Pi.single_eq_same _ _)
  exact ⟨h, by rw [map_neg,h]⟩

/-- The tangent vectors of the parametrization used in Stokes' boundary
integral are annihilated by the same conormal. -/
theorem face_tangent {w : Fin n → ℝ} (hw : Patch.face w ∈ P.patch.domain)
    (v : Fin n → ℝ) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u (P.patch.param (Patch.face w))
      (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,E) (P.patch.param ∘ Patch.face) w v) = 0 := by
  have hs := P.patch.smooth.contMDiffAt (P.patch.open_domain.mem_nhds hw)
  have h := mfderiv_comp w (hs.mdifferentiableAt (by simp))
    (((faceMap_smooth n 0 0).differentiable (by simp)) w).mdifferentiableAt
  have hface : fderiv ℝ Patch.face w = faceLinear n 0 := faceMap_fderiv n 0 0 w
  rw [mfderiv_eq_fderiv,hface] at h
  rw [h]
  exact (P.normal_derivative hw (Fin.insertNth_apply_same _ _ _) (faceLinear n 0 v)).trans
    (by rw [faceLinear_apply,Fin.insertNth_apply_same])

end LevelChart

namespace PositiveAtlas
variable (R : PositiveAtlas E M n) (hu : Continuous u) (C : ∀ x, LevelChart R u x)

theorem level_boundary : (R.level hu C).boundary = {x | u x = 0} := by
  ext x
  constructor
  · intro hx
    exact ((C x).levels x (C x).mem).mpr (((R.level hu C).mem_boundary x
      ⟨(R.level hu C).boundary_subset hx,(C x).mem⟩).mp hx)
  · intro hx
    exact ((R.level hu C).mem_boundary x ⟨(show u x = 0 from hx).ge,(C x).mem⟩).mpr
      (((C x).levels x (C x).mem).mp hx)

include hu C in
theorem level_interior : interior {x | 0 ≤ u x} = {x | 0 < u x} := by
  ext x
  constructor
  · intro hx
    exact lt_of_le_of_ne (show 0 ≤ u x from interior_subset hx)
      (fun h => (C x).not_interior (C x).mem h.symm hx)
  · intro hx
    exact mem_interior_iff_mem_nhds.mpr (hu.continuousAt.preimage_mem_nhds (Ici_mem_nhds hx))

include hu C in
theorem level_zero_eq_frontier : {x | u x = 0} = frontier {x | 0 ≤ u x} := by
  rw [frontier,(isClosed_le continuous_const hu).closure_eq,R.level_interior hu C]
  ext x
  exact ⟨fun h => ⟨(show u x = 0 from h).ge,not_lt.mpr (show u x = 0 from h).le⟩,
    fun h => le_antisymm (not_lt.mp h.2) h.1⟩

theorem level_boundary_eq_frontier :
    (R.level hu C).boundary = frontier {x | 0 ≤ u x} :=
  (R.level_boundary hu C).trans (R.level_zero_eq_frontier hu C)

end PositiveAtlas
end ANNS.EmbeddedBoundary

#print axioms ANNS.EmbeddedBoundary.PositiveAtlas.level_boundary
#print axioms ANNS.EmbeddedBoundary.PositiveAtlas.level_zero_eq_frontier
#print axioms ANNS.EmbeddedBoundary.PositiveAtlas.level_boundary_eq_frontier
#print axioms ANNS.EmbeddedBoundary.LevelChart.normal_derivative
#print axioms ANNS.EmbeddedBoundary.LevelChart.inward_outward
#print axioms ANNS.EmbeddedBoundary.LevelChart.face_tangent
