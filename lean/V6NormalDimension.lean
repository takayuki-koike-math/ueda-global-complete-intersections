import SliceZero
import SliceAtlas
import IdealRank

/-! # Codimension of the common zero set in Theorem 1.1

Compare the germ of the closed embedding with the submanifold cut out by
the submersion in a local frame. The dimensions of X and Y are independent
inputs. No relation between them and the number of sections is assumed. -/
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Normal
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {N n r : ℕ}
    {M : Modules.Mod AX.object.space.toRingedSpace} {s : Fin r → Frame.sec M ⊤}
    {bx : AX.Pure N}

/-- Surjectivity at the common zeros, in one local frame at each point. -/
def Transverse (i : A.object ⟶ AX.object) (bx : AX.Pure N)
    {M : Modules.Mod AX.object.space.toRingedSpace} (s : Fin r → Frame.sec M ⊤) : Prop :=
  ∀ p : Y, ∃ (W : Opens X) (a : Frame M W), i.val.base p ∈ W ∧
    components s a (i.val.base p) = 0 ∧
      Surjective (fderiv ℂ (components s a ∘ (bx.coord (i.val.base p)).symm)
        (bx.coord (i.val.base p) (i.val.base p)))

theorem codimension (hi : ClosedEmbedding.Presentation i)
    (tr : Transverse i bx s) (hz : NoOtherZeros i s) (y : Y) :
    N = A.dim y + r := by
  let S : Set X := range i.val.base
  have hr : r ≤ N := by
    obtain ⟨_,a,_,_,hs⟩ := tr y
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℂ (components s a ∘ (bx.coord (i.val.base y)).symm)
        (bx.coord (i.val.base y) (i.val.base y))).toLinearMap) hs
    simpa [H] using h
  have hd : N = (N-r)+r := by omega
  have he : ∀ p : S, ∃ w : X → H r, AX.Good w p.val ∧
      (∀ᶠ z in 𝓝 p.val, z ∈ S ↔ w z = 0) ∧
      Surjective (fderiv ℂ (w ∘ (bx.coord p.val).symm) (bx.coord p.val p.val)) := by
    rintro ⟨_,u,rfl⟩
    obtain ⟨W,a,ha,_,hs⟩ := tr u
    refine ⟨components s a,components_good s a ha,?_,hs⟩
    filter_upwards [W.isOpen.eventually_mem ha] with z h
    refine ⟨?_,hz z W a h⟩
    rintro ⟨v,rfl⟩
    obtain ⟨_,b,hb,hz',_⟩ := tr v
    rw [components_change s a b h hb,hz',smul_zero]
  obtain ⟨B,hB⟩ := slice_submanifold bx hd hi.closed.isClosed_range he
  let p : S := ⟨i.val.base y,y,rfl⟩
  have hj := IdealSequence.image_germ_dimension B.presentation p
  have hS : range B.inclusionMap.val.base = S := Subtype.range_val
  rw [hS,hB] at hj
  have hdim : A.dim y = N-r := by
    exact_mod_cast (IdealSequence.image_germ_dimension hi y).symm.trans hj
  omega

theorem dimension [Nonempty Y] (by' : A.Pure n) (hi : ClosedEmbedding.Presentation i)
    (tr : Transverse i bx s) (hz : NoOtherZeros i s) : N = n+r := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (codimension hi tr hz y).trans (congrArg (· + r) (by' y))

end
end KT3.CI.Normal
#print axioms KT3.CI.Normal.codimension
#print axioms KT3.CI.Normal.dimension
