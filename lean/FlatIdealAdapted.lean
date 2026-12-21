import FlatIdealLift
import ANNS.ChapterIII.FlatLineCriterionSections

/-! # Ambient frames with unitary transitions on a closed subspace -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.FlatIdeal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {U V W : Opens X} {O : Opens Y} {y : Y}

open AnalyticGeometry.Cartier.Pullback

variable {M : Modules.Mod AX.object.space.toRingedSpace}

variable (hM : Modules.Invertible M) (b : Framing (pull i M))

include hi hM in
theorem adapted (y : Y) :
    ∃ (V : Opens X) (g : Frame M V) (j : b.I) (k : pre i V ≤ b.family j),
      i.val.base y ∈ V ∧ coeff (along i g) (b.frame j) le_rfl k = 1 := by
  let d := (RankDescent.Frames.ofRank hM).line
  obtain ⟨a,ha⟩ := FlatLine.covers (X := AX.object) d (i.val.base y)
  obtain ⟨j,hj⟩ := FlatLine.covers (X := A.object) b y
  obtain ⟨V,hy,_,g,k,hg⟩ := liftFrame hi ha hj (d.frame a) (b.frame j)
  exact ⟨V,g,j,k,hy,hg⟩

theorem unit (hb : FlatLine.Unitary (X := A.object) b) (j k : b.I)
    (hj : O ≤ b.family j) (hk : O ≤ b.family k) (p : O) :
    ‖A.object.value p (coeff (b.frame j) (b.frame k) hj hk)‖ = 1 := by
  let m : O ≤ b.family j ⊓ b.family k := le_inf hj hk
  change ‖A.object.value p (coeff (b.frame j) (b.frame k)
    (m.trans inf_le_left) (m.trans inf_le_right))‖ = 1
  rw [narrow (b.frame j) (b.frame k) inf_le_left inf_le_right m]
  exact (congrArg norm (A.object.value_res m _ p)).trans (hb j k ⟨p.val,m p.property⟩)

include hi hM in
theorem ambient (hb : FlatLine.Unitary (X := A.object) b) :
    ∃ (G : Y → Opens X) (e : ∀ p, Frame M (G p)),
      (∀ p, i.val.base p ∈ G p) ∧
      ∀ p q y, i.val.base y ∈ G p → i.val.base y ∈ G q →
        ‖LinePull.coeffAt e p q (i.val.base y)‖ = 1 := by
  choose G e j k he using adapted hi hM b
  refine ⟨G,e,fun p => (he p).1,?_⟩
  intro p q y hp hq
  let T := pre i (G p) ⊓ pre i (G q)
  let z : T := ⟨y,hp,hq⟩
  have h := LinePull.restricted_coeff (O := fun p => pre i (G p)) i e
    (fun _ _ => Iff.rfl) p q T inf_le_left inf_le_right z
  refine (congrArg norm h.symm).trans ?_
  have w := matched (b.frame (j p)) (b.frame (j q)) (along i (e p)) (along i (e q))
    (k p) (k q) (he p).2 (he q).2 (S := T) inf_le_left inf_le_right
  exact (congrArg (fun s => ‖A.object.value z s‖) w).trans
    (unit b hb (j p) (j q) (inf_le_left.trans (k p)) (inf_le_right.trans (k q)) z)

include hi hM in
theorem ambient_of_flat (hf : SpaceBundle.Flat.definition_2_123 A.object (pull i M) 1) :
    ∃ (G : Y → Opens X) (e : ∀ p, Frame M (G p)),
      (∀ p, i.val.base p ∈ G p) ∧
      ∀ p q y, i.val.base y ∈ G p → i.val.base y ∈ G q →
        ‖LinePull.coeffAt e p q (i.val.base y)‖ = 1 := by
  obtain ⟨u⟩ := hf
  exact ambient hi hM u.frames.line (FlatLine.unitary_of_structure u)

end
end KT3.FlatIdeal
#print axioms KT3.FlatIdeal.adapted
#print axioms KT3.FlatIdeal.unit
#print axioms KT3.FlatIdeal.ambient
#print axioms KT3.FlatIdeal.ambient_of_flat
