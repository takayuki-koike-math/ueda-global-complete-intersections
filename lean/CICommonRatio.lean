import CISelectedJets

/-! # The common scalar on overlaps of the selected ambient products -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


namespace Selection
variable {T : Opens X} [T2Space Y] (S : Selection D n T) {a b : Fin S.count}

omit [T2Space Y] in
theorem in_frame (a : Fin S.count) : S.domain a ≤ D.G (S.g a) :=
  ((S.prod a).domain_extension (S.width a)).trans ((S.prod a).extension_le.trans inf_le_left)

/-- This is an identity of vectors, also at the zeros of individual components. -/
theorem common_ratio (ha : p ∈ S.base a) (hb : p ∈ S.base b) :
    let t := transition S.main.N a b p
    ∃ f : X → ℂ, (∀ x, x ∈ S.domain a ⊓ S.domain b → AX.Good f x ∧
       1 + f x ≠ 0 ∧ t • D.w (S.g b) x = (1 + f x) • D.w (S.g a) x) ∧
      (∀ᶠ y in 𝓝 p, f (i.val.base y) = 0) := by
  intro t
  let g := D.factor (S.g b) (S.g a)
  have ht : t = D.t (S.g a) (S.g b) p := S.main.read ha hb
  refine ⟨fun x => t * g x - 1,?_,?_⟩
  · intro x hx
    have ha' := S.in_frame a hx.1
    have hb' := S.in_frame b hx.2
    have hg : AX.Good g x := D.factor_good hb' ha'
    refine ⟨?_,?_,?_⟩
    · exact (analyticAt_const.mul hg).sub analyticAt_const
    · rw [add_sub_cancel]
      have hne : D.factor (S.g b) (S.g a) x ≠ 0 :=
        ratio_ne (D.frame (S.g b)) (D.frame (S.g a)) hb' ha'
      exact mul_ne_zero (transition_ne _ _ _ _) hne
    · rw [add_sub_cancel,D.change hb' ha',smul_smul]
  · have ha' := S.in_frame _ ((S.domain_trace _ _).mpr ha)
    have hb' := S.in_frame _ ((S.domain_trace _ _).mpr hb)
    filter_upwards [D.t_const hb' ha'] with y hy
    change t * D.t (S.g b) (S.g a) y - 1 = 0
    rw [ht,hy,D.t_mul ha' hb' ha',D.self ha',sub_self]

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.in_frame
#print axioms KT3.CI.Selection.common_ratio
