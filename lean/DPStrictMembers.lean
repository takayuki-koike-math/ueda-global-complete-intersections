import DPProjectedLimit

/-! # Strict transforms of subfamilies in arbitrary blow-up charts -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

open HolBundle
variable {X Y : TopCat.{0}} [T1Space X] {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {F : HolBundle.Object AX 1}
    {s : Fin m → Descent.Frame.sec F.sheaf ⊤} (c : Center AX (i.val.base q) r)
    {z : c.space}

open Blow Blow.Divide


variable {t : Fin m → Descent.Frame.sec (corrected c F).sheaf ⊤} (ht : Factorizes c F s t)

include ht in
theorem off_member (j : Fin m) (hn : c.proj z ≠ i.val.base q) :
    z ∈ zeroSet t j ↔ c.proj z ∈ zeroSet s j := by
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame F.rank (c.proj z)
  have hz : z ∈ domain c U none := ⟨hu,hn⟩
  rw [zero_iff t (Divide.basis c F a none) hz,zero_iff s a hu,ht U a none z hu hn]
  change _ ↔ ((1 : ℂ) • components t (Divide.basis c F a none) z) j = 0
  rw [one_smul]

include ht in
/-- Strict transformation commutes with taking any subfamily here, because
the original tuple has full rank at the blow-up center. -/
theorem subfamily (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    {l : ℕ} (J : Fin l → Fin m) (hj : Function.Injective J) :
    (⋂ j, zeroSet t (J j)) = transform c (⋂ j, zeroSet s (J j)) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hp : c.proj x = i.val.base q
    · let P : H m →L[ℂ] H l := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (J j)
      have hs : Function.Surjective P := by
        intro v
        refine ⟨Function.extend J v 0,?_⟩
        funext j
        exact hj.extend_apply v 0 j
      have h0 : ∀ (W : Opens c.space) (b : Descent.Frame (corrected c F).sheaf W),
          x ∈ W → P (components t b x) = 0 := by
        intro W b hw
        funext j
        exact (zero_iff t b hw _).mp (mem_iInter.mp hx j)
      rw [transform,mem_closure_iff_frequently]
      apply (projected_limit c P hs bx tr ht hp h0).mono
      rintro y ⟨hn,hy⟩
      exact ⟨hn,mem_iInter.mpr fun j U a hu => congrFun (hy U a hu) j⟩
    exact subset_closure ⟨hp,mem_iInter.mpr fun j =>
      (off_member c ht _ hp).mp (mem_iInter.mp hx j)⟩
  apply closure_minimal _ (isClosed_iInter fun _ => zero_closed t _)
  rintro x ⟨hn,hx⟩
  exact mem_iInter.mpr fun j => (off_member c ht _ hn).mpr (mem_iInter.mp hx j)

include ht in
theorem member (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s) (j : Fin m) :
    zeroSet t j = transform c (zeroSet s j) := by
  simpa only [iInter_const] using subfamily c ht bx tr (fun _ : Fin 1 => j)
    (fun _ _ _ => Subsingleton.elim _ _)

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.off_member
#print axioms KT3.CI.DP.Strict.subfamily
#print axioms KT3.CI.DP.Strict.member
