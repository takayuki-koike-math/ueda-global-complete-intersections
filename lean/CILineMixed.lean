import CILineEdges

/-! # Mixed transition factors between two unrelated choices of adapted local frames -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r : ℕ}
    {a b c p : Y} {x : X} {V : Opens X}
open AnalyticGeometry.Cartier.Pullback

namespace LineAtlas
variable (D : LineAtlas i r)

structure Reframe where
  G : Y → Opens X
  frame : ∀ a, Frame D.M (G a)
  center : ∀ a, i.val.base a ∈ G a
  unit : ∀ a b p, i.val.base p ∈ G a → i.val.base p ∈ G b →
    ‖LinePull.coeffAt frame a b (i.val.base p)‖ = 1

namespace Reframe
variable {D} (E : D.Reframe)

abbrev atlas : LineAtlas i r := ⟨D.M,D.inv,D.s,E.G,E.frame,E.center,E.unit⟩

def refl (D : LineAtlas i r) : D.Reframe := ⟨D.G,D.frame,D.center,D.unit⟩

theorem represent (F : LineAtlas i r) (he : D.M = F.M) (hs : HEq D.s F.s) :
    ∃ B : D.Reframe, B.atlas = F := by
  rcases D with ⟨M,h,s,G,f,z,u⟩
  rcases F with ⟨N,k,t,H,g,y,v⟩
  change M = N at he
  subst N
  change HEq s t at hs
  cases eq_of_heq hs
  exact ⟨⟨H,g,y,v⟩,rfl⟩

def cross (a b : Y) (x : X) : ℂ :=
  Atlas.extend (A := AX) (W := D.G a ⊓ E.G b) (coeff (D.frame a) (E.frame b)
    inf_le_left inf_le_right) x

def phase (a b p : Y) : ℂ := E.cross a b (i.val.base p)

theorem cross_good (ha : x ∈ D.G a) (hb : x ∈ E.G b) : AX.Good (E.cross a b) x :=
  Atlas.extend_good (A := AX) (W := D.G a ⊓ E.G b) _ ⟨ha,hb⟩

theorem cross_eq (ha : V ≤ D.G a) (hb : V ≤ E.G b) (z : V) :
    E.cross a b z.val =
      AX.object.value z (coeff (D.frame a) (E.frame b) ha hb) := by
  let U := D.G a ⊓ E.G b
  let k : V ≤ U := le_inf ha hb
  let u : U := ⟨z.val,k z.property⟩
  let w : AX.Ring U := coeff (D.frame a) (E.frame b) inf_le_left inf_le_right
  have e := FlatIdeal.narrow (D.frame a) (E.frame b) inf_le_left inf_le_right k
  exact (Atlas.extend_eq w u).trans ((Atlas.value (A := AX) (W := U) w u).symm.trans
    (((AX.object.value_res k w z).symm).trans (congrArg (AX.object.value z) e.symm)))

theorem cross_ne (ha : x ∈ D.G a) (hb : x ∈ E.G b) : E.cross a b x ≠ 0 := by
  let V := D.G a ⊓ E.G b
  let v : V := ⟨x,ha,hb⟩
  refine ne_of_eq_of_ne (E.cross_eq inf_le_left inf_le_right v) ?_
  exact ((Descent.Frame.trans (D.frame a) (E.frame b) inf_le_left inf_le_right).isUnit.map
    (AX.object.value (U := V) v)).ne_zero

theorem phase_ne (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ E.G b) :
    E.phase a b p ≠ 0 := E.cross_ne ha hb

theorem mul_phase (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ D.G b)
    (hc : i.val.base p ∈ E.G c) :
    D.t a b p * E.phase b c p = E.phase a c p := by
  let V := (D.G a ⊓ D.G b) ⊓ E.G c
  let v : V := ⟨i.val.base p,⟨ha,hb⟩,hc⟩
  let ka : V ≤ D.G a := inf_le_left.trans inf_le_left
  let kb : V ≤ D.G b := inf_le_left.trans inf_le_right
  let kc : V ≤ E.G c := inf_le_right
  change D.factor a b v.val * E.cross b c v.val = E.cross a c v.val
  rw [D.factor_eq ka kb v,E.cross_eq kb kc v,E.cross_eq ka kc v,← map_mul,coeff_mul]

theorem phase_mul (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ E.G b)
    (hc : i.val.base p ∈ E.G c) :
    E.phase a b p * E.atlas.t b c p = E.phase a c p := by
  let V := (D.G a ⊓ E.G b) ⊓ E.G c
  let v : V := ⟨i.val.base p,⟨ha,hb⟩,hc⟩
  let ka : V ≤ D.G a := inf_le_left.trans inf_le_left
  let kb : V ≤ E.G b := inf_le_left.trans inf_le_right
  let kc : V ≤ E.G c := inf_le_right
  change E.cross a b v.val * E.atlas.factor b c v.val = E.cross a c v.val
  rw [E.cross_eq ka kb v,E.atlas.factor_eq kb kc v,E.cross_eq ka kc v,← map_mul]
  exact congrArg (AX.object.value v) (coeff_mul (D.frame a) (E.frame b) (E.frame c) ka kb kc)

theorem change (ha : x ∈ D.G a) (hb : x ∈ E.G b) :
    D.w a x = E.cross a b x • E.atlas.w b x := by
  let V := D.G a ⊓ E.G b
  let v : V := ⟨x,ha,hb⟩
  let ka : V ≤ D.G a := inf_le_left
  let kb : V ≤ E.G b := inf_le_right
  funext l
  change D.w a v.val l = E.cross a b v.val * E.atlas.w b v.val l
  rw [E.cross_eq ka kb v,D.w_eq ka v l,E.atlas.w_eq kb v l,← map_mul]
  congr 1
  rw [coeff,mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one]
  exact congrArg (val (D.frame a) ka) (vec_val (E.frame b) kb (resM le_top (D.s l))).symm

end Reframe

end LineAtlas
end
end KT3.CI
#print axioms KT3.CI.LineAtlas.Reframe.represent
#print axioms KT3.CI.LineAtlas.Reframe.cross_good
#print axioms KT3.CI.LineAtlas.Reframe.cross_eq
#print axioms KT3.CI.LineAtlas.Reframe.cross_ne
#print axioms KT3.CI.LineAtlas.Reframe.phase_ne
#print axioms KT3.CI.LineAtlas.Reframe.mul_phase
#print axioms KT3.CI.LineAtlas.Reframe.phase_mul
#print axioms KT3.CI.LineAtlas.Reframe.change
