import FlatIdealAdapted
import NormalPicardUnit

/-! # Global sections in frames matching a flat structure along the closed subspace -/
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

structure LineAtlas (i : A.object ⟶ AX.object) (r : ℕ) where
  M : Modules.Mod AX.object.space.toRingedSpace
  inv : Modules.Invertible M
  s : Fin r → Frame.sec M ⊤
  G : Y → Opens X
  frame : ∀ a, Frame M (G a)
  center : ∀ a, i.val.base a ∈ G a
  unit : ∀ a b p, i.val.base p ∈ G a → i.val.base p ∈ G b →
    ‖LinePull.coeffAt frame a b (i.val.base p)‖ = 1

namespace LineAtlas

def ofFlat (hi : ClosedEmbedding.Presentation i)
    {M : Modules.Mod AX.object.space.toRingedSpace} (hM : Modules.Invertible M)
    (s : Fin r → Frame.sec M ⊤)
    (hf : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1) : LineAtlas i r :=
  let h := FlatIdeal.ambient_of_flat hi hM hf
  ⟨M,hM,s,h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2⟩

variable (D : LineAtlas i r)

def w (a : Y) (x : X) (l : Fin r) : ℂ :=
  Atlas.extend (A := AX) (W := D.G a)
    (val (D.frame a) le_rfl (resM le_top (D.s l))) x

def factor (a b : Y) (x : X) : ℂ :=
  LinePull.coeffAt D.frame a b x

def t (a b p : Y) : ℂ := D.factor a b (i.val.base p)

theorem good (ha : x ∈ D.G a) (l : Fin r) : AX.Good (fun z => D.w a z l) x :=
  Atlas.extend_good (A := AX) (W := D.G a) _ ha

theorem factor_good (ha : x ∈ D.G a) (hb : x ∈ D.G b) : AX.Good (D.factor a b) x :=
  Atlas.extend_good (A := AX) (W := D.G a ⊓ D.G b) _ ⟨ha,hb⟩

theorem factor_eq (ha : V ≤ D.G a) (hb : V ≤ D.G b) (z : V) :
    D.factor a b z.val =
      AX.object.value z (coeff (D.frame a) (D.frame b) ha hb) := by
  let U := D.G a ⊓ D.G b
  let k : V ≤ U := le_inf ha hb
  let u : U := ⟨z.val,k z.property⟩
  let w : AX.Ring U := coeff (D.frame a) (D.frame b) inf_le_left inf_le_right
  have e := FlatIdeal.narrow (D.frame a) (D.frame b) inf_le_left inf_le_right k
  exact (Atlas.extend_eq w u).trans ((Atlas.value (A := AX) (W := U) w u).symm.trans
    (((AX.object.value_res k w z).symm).trans (congrArg (AX.object.value z) e.symm)))

theorem factor_mul (ha : x ∈ D.G a) (hb : x ∈ D.G b) (hc : x ∈ D.G c) :
    D.factor a b x * D.factor b c x = D.factor a c x := by
  let V := (D.G a ⊓ D.G b) ⊓ D.G c
  let v : V := ⟨x,⟨ha,hb⟩,hc⟩
  let ka : V ≤ D.G a := inf_le_left.trans inf_le_left
  let kb : V ≤ D.G b := inf_le_left.trans inf_le_right
  let kc : V ≤ D.G c := inf_le_right
  change D.factor a b v.val * D.factor b c v.val = D.factor a c v.val
  rw [D.factor_eq ka kb v,D.factor_eq kb kc v,D.factor_eq ka kc v,← map_mul,coeff_mul]

theorem t_mul (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ D.G b)
    (hc : i.val.base p ∈ D.G c) :
    D.t a b p * D.t b c p = D.t a c p :=
  D.factor_mul ha hb hc

theorem t_ne (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ D.G b) :
    D.t a b p ≠ 0 := by
  have h : ‖D.t a b p‖ = 1 := D.unit a b p ha hb
  intro e
  rw [e,norm_zero] at h
  exact zero_ne_one h

theorem t_const (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ D.G b) :
    ∀ᶠ y in 𝓝 p, D.t a b y = D.t a b p := by
  have h : A.Good (D.t a b) p := (D.factor_good ha hb).comp (Atlas.regular_of_morphism i p)
  apply HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness.near_constant h
  filter_upwards [i.val.base.hom.continuous.continuousAt.eventually
    ((D.G a ⊓ D.G b).isOpen.eventually_mem (show i.val.base p ∈ D.G a ⊓ D.G b from ⟨ha,hb⟩))]
    with y hy
  exact D.unit a b y hy.1 hy.2


theorem w_eq (ha : V ≤ D.G a) (z : V) (l : Fin r) :
    D.w a z.val l = AX.object.value z (val (D.frame a) ha (resM le_top (D.s l))) := by
  let u : D.G a := ⟨z.val,ha z.property⟩
  let w : AX.Ring (D.G a) := val (D.frame a) le_rfl (resM le_top (D.s l))
  have e := val_res (D.frame a) le_rfl ha (resM le_top (D.s l))
  rw [Descent.res_comp] at e
  exact (Atlas.extend_eq w u).trans ((Atlas.value (A := AX) (W := D.G a) w u).symm.trans
    (((AX.object.value_res ha w z).symm).trans (congrArg (AX.object.value z) e.symm)))

theorem change (ha : x ∈ D.G a) (hb : x ∈ D.G b) :
    D.w a x = D.factor a b x • D.w b x := by
  let V := D.G a ⊓ D.G b
  let v : V := ⟨x,ha,hb⟩
  let ka : V ≤ D.G a := inf_le_left
  let kb : V ≤ D.G b := inf_le_right
  funext l
  change D.w a v.val l = D.factor a b v.val * D.w b v.val l
  rw [D.factor_eq ka kb v,D.w_eq ka v l,D.w_eq kb v l,← map_mul]
  congr 1
  rw [coeff,mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,vec_val]

theorem self (ha : i.val.base p ∈ D.G a) : D.t a a p = 1 :=
  mul_left_cancel₀ (D.t_ne ha ha) ((D.t_mul ha ha ha).trans (mul_one _).symm)

theorem t_inv (ha : i.val.base p ∈ D.G a) (hb : i.val.base p ∈ D.G b) :
    D.t b a p = (D.t a b p)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((D.t_mul ha hb ha).trans (D.self ha))

end LineAtlas
end
end KT3.CI
#print axioms KT3.CI.LineAtlas.ofFlat
#print axioms KT3.CI.LineAtlas.good
#print axioms KT3.CI.LineAtlas.factor_good
#print axioms KT3.CI.LineAtlas.factor_eq
#print axioms KT3.CI.LineAtlas.factor_mul
#print axioms KT3.CI.LineAtlas.t_mul
#print axioms KT3.CI.LineAtlas.t_ne
#print axioms KT3.CI.LineAtlas.t_const
#print axioms KT3.CI.LineAtlas.w_eq
#print axioms KT3.CI.LineAtlas.change
#print axioms KT3.CI.LineAtlas.self
#print axioms KT3.CI.LineAtlas.t_inv
