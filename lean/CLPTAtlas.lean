import CLPTBundle
import CLPTSmallPotential
import CLPTMatched
import CLPTDuo
import CoordinateChoice
import PotentialPhase

/-! # Common coordinate neighborhoods and the gauge from actual real potentials

Use balls in the chosen charts inside open sets trivializing the ideal.
The differences of the primitives give the actual unitary transition
functions on these same balls. Dualizing reverses their sign.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open KT3.CanonicalDual KT3.IdealSequence KT3.LaurentFamily
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext Cech.realModule
    AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object} {q : ℕ}
    {bx : AX.Pure (q+1+1)} (hi : ClosedEmbedding.Presentation i) (by' : A.Pure (q+1))

open CoordinateChoice
include hi by' in
theorem ideal_ball (bx : AX.Pure (q+1+1)) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ (U : Set X) ⊆ (bx.coord x).source ∧
      Potential.Admissible bx U ∧ Nonempty (Frame (sheaf i) U) := by
  let F := Frames.ofRank (rank_one hi bx by')
  obtain ⟨j,hj⟩ := F.around x
  let e := bx.coord x
  obtain ⟨r,hr,h⟩ := radius e (bx.mem x) ((F.U j).isOpen.mem_nhds hj)
  let B := Metric.ball (e x) r
  have ht : B ⊆ e.target := fun _ hz => (h (Metric.ball_subset_closedBall hz)).1
  let U := patch e B Metric.isOpen_ball ht
  have hm : x ∈ U := (patch_mem e Metric.isOpen_ball ht).mpr ⟨bx.mem x,Metric.mem_ball_self hr⟩
  have hs : (U : Set X) ⊆ e.source := fun _ hz => ((patch_mem e Metric.isOpen_ball ht).mp hz).1
  have hk : U ≤ F.U j := by
    rintro _ ⟨z,hz,rfl⟩
    exact (h (Metric.ball_subset_closedBall hz)).2
  refine ⟨U,hm,hs,Potential.Chart.admissible ?_,⟨((F.e j).restrict hk).lineFrame⟩⟩
  refine ⟨x,hs,?_,x,hm⟩
  change Convex ℝ (e '' (patch e B Metric.isOpen_ball ht : Set X))
  rw [patch_image]
  exact convex_ball (e x) r

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (gx : Fundamental.Metric bx) (hx : gx.Kahler) (a : KahlerOne.Space gx)

theorem gauge_frames {J : Type} {W : J → Opens X} (cov : iSup W = ⊤)
    (P : Potential W) (hp : Potential.Differential gx a P) :
    ∃ f : ∀ j, Frame (FlatPicard.realize AX (gauge gx hx a)).sheaf (W j),
      ∀ j k x, x ∈ W j → x ∈ W k →
        Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)) * (ratio (f j) (f k) x)⁻¹ =
          Complex.exp (HodgeGauge.factor * (P.p k x : ℂ)) := by
  let F := FlatPicard.realize AX (gauge gx hx a)
  have cl := turnEdges_closed P.closed
  have hu : gauge gx hx a = Cech.classOf cov (turnEdges P.edge) cl := by
    rw [potential_class gx hx cov a P hp,change_class]
    rfl
  have he : sheafI AX.object (Cech.classOf cov (turnEdges P.edge) cl) = Line.cl F :=
    (congrArg (sheafI AX.object) hu.symm).trans (FlatPicard.realize_class AX _).symm
  let f := FlatPicard.frames F cov cl he
  refine ⟨f,?_⟩
  intro j k x hj hk
  have hr : ratio (f j) (f k) x = transition (turnEdges P.edge) j k x :=
    (ratio_val (f j) (f k) ⟨x,hj,hk⟩).trans (FlatPicard.factor F cov cl he j k ⟨x,hj,hk⟩)
  rw [hr,transition,turnEdges_value P.edge hj hk,P.value _ _ _ hj hk]
  have ht := HodgeGauge.parallel_frame_turn (P.p j x) (P.p k x) rfl rfl
  apply inv_injective
  rw [mul_inv_rev,inv_inv,← Complex.exp_neg,← Complex.exp_neg]
  exact ht

theorem compatible_atlas :
    ∃ W : X → Opens X, iSup W = ⊤ ∧ (∀ j, Potential.Admissible bx (W j)) ∧
      ∃ P : Potential W, Potential.Differential gx a P ∧
        ∃ D : ∀ j, Duo (BundleLine hi bx by' (FlatPicard.realize AX (gauge gx hx a)))
          (idealLine hi bx by') (W j),
          (∀ j, (D j).c = ⟨_,bx.coord j⟩) ∧
          Compatible D (fun j x => Complex.exp (HodgeGauge.factor * (P.p j x : ℂ))) := by
  choose W hw hs had hr using ideal_ball hi by' bx
  let r : ∀ j, Frame (sheaf i) (W j) := fun j => Classical.choice (hr j)
  have cov : iSup W = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hw x⟩
  obtain ⟨P,hp⟩ := Potential.exists_admissible gx a hx had
  obtain ⟨f,hf⟩ := gauge_frames gx hx a cov P hp
  let F := FlatPicard.realize AX (gauge gx hx a)
  let D : ∀ j, Duo (BundleLine hi bx by' F) (idealLine hi bx by') (W j) :=
    fun j => ⟨⟨_,bx.coord j⟩,bx.admitted j,fun _ hj => hs j hj,
      twistedFrame hi bx by' F (f j) (r j),originalFrame hi bx by' (r j)⟩
  refine ⟨W,cov,had,P,hp,D,fun _ => rfl,?_⟩
  intro j k x hj hk
  have he : (D j).left.coefficient (D k).left 0 0 x =
      (D j).right.coefficient (D k).right 0 0 x * (ratio (f j) (f k) x)⁻¹ :=
    twisted_change hi bx by' F (f j) (r j) (f k) (r k) hj hk
  rw [he,mul_left_comm,hf j k x hj hk]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.ideal_ball
#print axioms KT3.CI.CLPT.gauge_frames
#print axioms KT3.CI.CLPT.compatible_atlas
