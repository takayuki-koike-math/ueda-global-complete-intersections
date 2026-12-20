import PanelWindows
import PieceTransport

/-! # Smooth extensions for each boundary patch and each selected panel -/
namespace ANNS.NormalTube.DiskTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E] [T2Space M]
    (T : DiskTube g F i) {t : ℝ}
    (hr : t < T.bound)
    {n : ℕ} {A : PositiveAtlas E M n} (s : Side)
    {x : M} (P : LevelChart A (fun y => s.definer t (T.radius y)) x)


include hr in
theorem continuous_projection_face :
    ContinuousOn (T.N.projection T.z ∘ param P.patch) (domain P.patch) := by
  intro z hz
  have he : s.definer t (T.radius (param P.patch z)) = 0 := by
    apply (P.levels _ (P.a.e.map_target hz)).mpr
    rw [P.a.e.right_inv hz]
    rfl
  rw [Side.definer_eq] at he
  have hm : T.radius (param P.patch z) = t :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by cases s <;> simp [Side.out]))
  exact (T.N.projection_smoothAt T.z (T.in_tube (hm.trans_lt hr))).continuousAt.comp_continuousWithinAt
    ((edge_smooth P.patch).continuousOn z hz)

end
end ANNS.NormalTube.DiskTube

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
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.EmbeddedBoundary
variable (hs : 0 < s) (hr : s < P.radius) (side : Side) (x : X)
    (B : letI := bx.charted
         LevelChart bx.positiveAtlas (fun z => side.definer s (SerreRestriction.radius hi gx by' z)) x)

def pieceReading (l : Fin P.C.count) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    let T := metricTube hi gx by'
    let D := T.localChart P.patchU P.patchU_mem (hr.trans_le P.bound_le) x B
    PiecePanel D.patch gy (centers bx) (P.param s) side s P.faceIndex (P.unsigned s)
      (projection hi gx by') P.C.first l := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  let y := projection hi gx by' x
  let k := P.focus y l
  let V := F.V k
  let c := by'.coord (F.point k)
  let Φ := Polar.angles (q+1)
  have hbound := hr.trans_le P.bound_le
  have hfr := hr.trans_le ((P.le l).trans (P.panel l).onPanel.le)
  have hc := P.focus_sub y l
  let D := T.localChart P.patchU P.patchU_mem hbound x B
  let G := F.oriented k
  let R := V.localRead_of T hbound P.patchU P.patchU_mem side B c Φ hs
    (hc.trans G.sub) (fun z hz _ => G.regular z (hc hz) _)
    (by
      intro z hz h
      obtain ⟨a,ha,f,hf,hd,hp⟩ := G.reference hs hfr z hz (hc h)
      let w := KT3.SerreTube.Face.insert s z
      refine ⟨a,ha,?_,?_⟩
      · exact (hd.comp w ((Polar.smooth.of_le (by simp)).contDiffAt)).congr_of_eventuallyEq hf
      · exact (Polar.jac_comp_pos (show 0 < w 0 from hs) (hd.differentiableAt one_ne_zero) hp).trans_eq
          (congrArg (fun D : Model (2*(q+1)+1) →L[ℝ] Model (2*(q+1)+1) => D.det)
            (hf.fderiv_eq (𝕜 := ℝ)).symm))
  have hsel (p : Y × ℝ) (hp : P.C.first p.1 = l) (hy : p.1 ∈ P.patchU y) :
      k = (P.atBase p.1).a := P.focus_eq hy hp
  refine ⟨V.circle s,c,by'.admitted (F.point k),Φ,Polar.angles_volume (q+1),
    V.coordinates T side D c Φ hs hbound R,V.projection_circle T hs hbound,?_,?_⟩
  · intro p hp hm
    have hy : p.1 ∈ P.patchU y := by
      rcases hm with h|h
      · exact (V.footprint T hs hbound P.patchU P.patchU_mem B h).2
      · rw [P.param_eq] at h
        exact (P.frame.footprint T hs hbound P.patchU P.patchU_mem B h).2
    change sphere gx by' (F.V k) s p = P.param s p
    rw [hsel p hp hy,P.param_selected]
  · intro p hm hp
    have hy := (V.footprint T hs hbound P.patchU P.patchU_mem B hm.2).2
    dsimp only [c,V]
    rw [hsel p hp hy]
    exact P.frame_at hs.le hr p.1 p.2

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms ANNS.NormalTube.DiskTube.continuous_projection_face
#print axioms KT3.SerreRestriction.NormalCover.Panels.pieceReading
