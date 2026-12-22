import DPBack
import DPHartogs

/-! # Extending forms from the punctured base and recovering them on the modification -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent HolBundle HolBundle.Presentation
open AnalyticGeometry.Adjunction
open KT3.KahlerOne
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section
variable {X Y : TopCat.{0}} {A : Atlas X} {B : Atlas Y} {n m : ℕ}
    (a : A.Pure n) (b : B.Pure m) (F : Y → X) {y : Y} {p : Y} {q : X}

open Atlas

theorem vanishes_dense {E : HolBundle.Object A n} (s : E.data.HolSections ⊤)
    {S : Set X} (hd : Dense S) (hz : ∀ x ∈ S, s.val ⟨x,trivial⟩ = 0) : s = 0 := by
  apply Subtype.ext
  funext z
  let x := z.val
  obtain ⟨j,hj⟩ := E.data.cover x
  have hs : E.data.Good (fun w => s.val ⟨w,trivial⟩) x :=
    (E.data.section_criterion s.val _ (fun _ => rfl)).mp s.property _ trivial
  have hc := ((E.data.good_iff hj).mp hs).continuousAt
  change s.val ⟨x,trivial⟩ = 0
  suffices h : E.data.read j x (s.val ⟨x,trivial⟩) = 0 by
    rw [← E.data.write_read hj (s.val ⟨x,trivial⟩),h,map_zero]
  by_contra ne
  obtain ⟨w,hw,hne⟩ := ((mem_closure_iff_frequently.mp (hd x)).and_eventually
    (hc.eventually_ne ne)).exists
  exact hne (by rw [hz w hw,map_zero])

variable (d : B.Pure n) (G : X → Y)

theorem tangent_onto (hf : B.RegularAt A F y) (hg : A.RegularAt B G (F y))
    (hi : G ∘ F =ᶠ[𝓝 y] id) : Function.Surjective (tangentAt a d F y) := by
  have hf' := (coordinates (d.admitted y) (a.admitted (F y)) (d.mem y) (a.mem _)).mp hf
  have hg' := (coordinates (a.admitted (F y)) (d.admitted y) (a.mem _) (by
    rw [show G (F y) = y from hi.self_of_nhds]; exact d.mem y)).mp hg
  have hj : Function.Injective (mapD a d F y (F y) y) :=
    (Chart.deriv_left_inverse hf' hg' (d.mem y) (a.mem _) hi).injective
  have onto : Function.Surjective (mapD a d F y (F y) y) :=
    by
      have h : Function.Injective (mapD a d F y (F y) y).toLinearMap := hj
      exact LinearMap.injective_iff_surjective.mp h
  intro w
  obtain ⟨v,hv⟩ := onto ((TA a).data.read (F y) (F y) w)
  refine ⟨(TA d).data.write y y v,?_⟩
  unfold tangentAt
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    (TA d).data.read_write (i := y) (d.mem y),hv,(TA a).data.write_read (i := F y) (a.mem _)]

/-- A map with a regular inverse off a single point and dense inverse image
of the complement cannot introduce holomorphic one-forms when the base has none. -/
theorem no_new_forms [T2Space Y] (hn : 2 ≤ n) (o : Y) (hg : A.Regular B G)
    (hf : ∀ z, z ≠ o → B.RegularAt A F z) (hi : ∀ z, G (F z) = z)
    (hd : Dense (F '' {z | z ≠ o})) (hz : Subsingleton (HolOne d)) :
    Subsingleton (HolOne a) := by
  apply subsingleton_of_forall_eq 0
  intro s
  obtain ⟨v,hv⟩ := extend_point d hn (Tangent.cotangent d) o (back a d F s)
    (fun y hy => back_good a d F s (by
      filter_upwards [isOpen_ne.eventually_mem hy] with z h
      exact hf z h))
  apply vanishes_dense (E := Tangent.cotangent a) s hd
  rintro _ ⟨y,hy,rfl⟩
  have h0 : back a d F s y = 0 := (hv y hy).symm.trans
    (by rw [hz.elim v 0]; rfl)
  change (s.val ⟨F y,trivial⟩ : Module.Dual ℂ ((TA a).V (F y))) = 0
  apply LinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := tangent_onto a F d G (hf y hy) (hg _) (Eventually.of_forall hi) w
  let l : Module.Dual ℂ ((TA d).V y) := back a d F s y
  have e : l = 0 := h0
  exact DFunLike.congr_fun e u

end
end KT3.CI.DP
#print axioms KT3.CI.DP.vanishes_dense
#print axioms KT3.CI.DP.tangent_onto
#print axioms KT3.CI.DP.no_new_forms
