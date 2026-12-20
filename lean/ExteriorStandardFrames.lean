import ExteriorPairedFrames

/-! # Normalized frames obtained from the rank-one ideal

Take the same local trivialization in the recovered bundle and in the
ideal sheaf. The ideal generator evaluates to the coordinate 1 by the
ANNS recovery formula. Use the holomorphic partner frame in both factors.
-/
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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


open Descent.Frame HolBundle.Presentation
open ANNS.ChapterIII.ComplexTangent

structure ReadingFrames (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) (x : X) where
  c : (Forms AX).Inside ⊤
  base : x ∈ c.val.base
  unitary : UnitaryTest c
  U : Opens X
  r : Descent.Frame (sheaf i) U
  e : (dualPresentation (idealBundle hi bx by')).Frame U
  h : c.val.base ≤ U
  normalized : ∀ y (hy : y ∈ c.val.base),
    (show Module.Dual ℂ ((idealBundle hi bx by').V y) from e.write y (Pi.single 0 1)) (idealValue hi bx by' r (h hy)) =
      c.val.frame.read y (fun _ => 1) 0

namespace ReadingFrames

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] [T2Space X] [SecondCountableTopology X] in
theorem scalar_at {U : Opens X} {x : X} (hx : x ∈ U) :
    ∃ c : (Forms AX).Inside ⊤, x ∈ c.val.base ∧ c.val.base ≤ U ∧ UnitaryTest c ∧
      ∀ y ∈ c.val.base, c.val.frame.read y (fun _ => 1) 0 = 1 := by
  obtain ⟨a,ha⟩ := (Forms AX).displays_cover x
  let d : (Forms AX).Inside ⊤ := ⟨IsUnitaryFlat.adapted (a.cut U) (), le_top⟩
  let B := IsUnitaryFlat.scalarPartners AX
  refine ⟨B.inside d,⟨⟨ha,hx⟩,Set.mem_univ x⟩,fun _ h => h.1.2,
    ⟨d,(IsUnitaryFlat.trivial AX 1).identity_matrix (a.cut U) (),rfl⟩,?_⟩
  intro y hy
  let F := (ProductBundle.bundle AX 1).localFrame ()
  have h : y ∈ (ProductBundle.bundle AX 1).U () := Set.mem_univ y
  change (B.frame F).read y (fun _ => 1) 0 = 1
  rw [B.frame_read F h]
  unfold F
  rw [Presentation.write_localFrame _ h,ProductBundle.write]
  change (1 : ℂ) * (Pi.single 0 1 : H 1) 0 = 1
  rw [Pi.single_eq_same,one_mul]

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] in
theorem exists_at (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) (x : X) :
    Nonempty (ReadingFrames hi bx by' x) := by
  let F := RankDescent.Frames.ofRank (rank_one hi bx by')
  obtain ⟨j,hx⟩ := F.around x
  let r : Descent.Frame (sheaf i) (F.U j) := (F.e j).lineFrame
  let B := (idealBundle hi bx by').data
  let e := (Partners.evaluation B).frame (B.localFrame j)
  obtain ⟨c,hm,h,hu,hs⟩ := scalar_at (AX := AX) hx
  refine ⟨⟨c,hm,hu,F.U j,r,e,h,?_⟩⟩
  intro y hy
  have hy' : y ∈ B.U j := h hy
  let g := idealValue hi bx by' r (h hy)
  have he : (show Module.Dual ℂ ((idealBundle hi bx by').V y) from e.write y (Pi.single 0 1)) g = (B.localFrame j).read y g 0 :=
    (Partners.evaluation B).frame_write (B.localFrame j) hy' 0 g
  rw [hs y hy,he,B.read_localFrame hy']
  have hc := congrFun (Gluing.recover_read (A := AX) F j le_rfl (vec r le_rfl 1) ⟨y,h hy⟩) 0
  refine hc.trans ?_
  change GeometricDescent.atPoint AX.functions (U := F.U j) ⟨y,h hy⟩
    (val r le_rfl (vec r le_rfl 1)) = 1
  rw [val_vec,map_one]

end ReadingFrames
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.ReadingFrames.scalar_at
#print axioms KT3.SerreRestriction.ReadingFrames.exists_at
