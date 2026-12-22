import ANNS.ChapterIII.AdjunctionSection
import ANNS.ChapterIII.CoordinateBundle

/-! # The direct sum of the restricted lines in the normal bundle formula

A vector in the sum is an actual tuple of line vectors. The coordinate
changes use the same line transition in each of the r components. -/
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

open Atlas
variable (L : HolBundle.Object A 1) (r : ℕ)

def sumCoordinates : Coordinates A (fun y => Fin r → L.V y) r where
  I := L.data.I
  U := L.data.U
  cover := L.data.cover
  read j y := {
    toFun v k := L.data.read j y (v k) 0
    map_add' u v := by funext k; simp only [Pi.add_apply,map_add]
    map_smul' a u := by funext k; simp only [Pi.smul_apply,map_smul,RingHom.id_apply] }
  write j y := {
    toFun v k := L.data.write j y (fun _ => v k)
    map_add' u v := by
      funext k
      exact map_add (L.data.write j y) (fun _ => u k) (fun _ => v k)
    map_smul' a u := by
      funext k
      exact map_smul (L.data.write j y) a (fun _ => u k) }
  left j y hy v := by
    funext k
    change L.data.write j y (fun _ => L.data.read j y (v k) 0) = v k
    have he : (fun _ : Fin 1 => L.data.read j y (v k) 0) = L.data.read j y (v k) :=
      funext fun l => congrArg (L.data.read j y (v k)) (Subsingleton.elim _ l)
    rw [he,L.data.write_read hy]
  right j y hy v := by
    funext k
    exact congrFun (L.data.read_write hy (fun _ => v k)) 0
  good i j y hi hj v := by
    apply good_pi.mpr
    intro k
    exact good_pi.mp ((L.data.good_iff hj).mp
      (L.data.good_write hi (good_const (fun _ : Fin 1 => v k)))) 0

abbrev copies : HolBundle.Object A r := (sumCoordinates L r).object

theorem copies_good {y : Y} {v : ∀ z, Fin r → L.V z} :
    (copies L r).data.Good v y ↔ ∀ k, L.data.Good (fun z => v z k) y := by
  obtain ⟨j,hj⟩ := L.data.cover y
  rw [(sumCoordinates L r).good_iff (i := j) hj,good_pi]
  apply forall_congr'
  intro k
  rw [L.data.good_iff hj,good_pi]
  refine ⟨fun h l => ?_,fun h => h 0⟩
  rw [Subsingleton.elim l 0]
  exact h

end
end KT3.CI.Normal
#print axioms KT3.CI.Normal.copies
#print axioms KT3.CI.Normal.copies_good
