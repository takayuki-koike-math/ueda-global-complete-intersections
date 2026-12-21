import SliceScalar

/-! # One-variable equations in the induced product cover -/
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
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

open JetEquations
namespace Selection

variable [T2Space Y] {T : Opens X} (S : Selection D n T)
    (a : A.object ⟶ B.object) (b : B.object ⟶ AX.object)
    (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y)
    (Q : Cover (D.along a b he) n S.base)
    (hg : Q.g = S.g)
    (hp : ∀ j p, p ∈ S.base j → ∀ᶠ z in 𝓝 (a.val.base p),
      ((Q.chart j).toProd z).1 = ((S.main.chart j).toProd (b.val.base z)).1)

include hg in
theorem aligned_frames : Q.frames = S.main.frames.along a b he := by
  cases Q with
  | mk g sub chart normal =>
    change g = S.g at hg
    subst g
    rfl

include hg hp in
theorem scalar_equations {v : H r} {F : Coefficients S.base (Fin (r+1))}
    (hf : S.main.Equations F) (hs : S.OnSlice a b he v F) :
    Q.Equations (scalarFamily F v) := by
  refine ⟨scalarFamily_hol hf.1 v,?_⟩
  intro m
  obtain ⟨u,W,_,_,ht,htr,hu,_⟩ := hs.2 m
  refine ⟨alongHead b u,(Q.ofType_iff _ _).mp ?_,?_⟩
  · rw [S.aligned_frames a b he Q hg]
    exact ht
  intro j p hj
  filter_upwards [(FlatIdeal.pre b (W j)).isOpen.eventually_mem ((htr j p).mpr hj),
    hp j p hj] with z hz hz'
  rw [hz',hg]
  funext l
  rw [scalarFamily_truncated,Subsingleton.elim l 0]
  exact (hu j z hz).2.2.2.2.symm

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.aligned_frames
#print axioms KT3.CI.Selection.scalar_equations
