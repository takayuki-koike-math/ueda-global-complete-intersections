import SliceZero
import SliceRadialBounds
import Lemma24Ambient

/-! # Restriction of the actual finite solutions of Lemma 2.4 to one variable -/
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
variable {T : Opens X} [T2Space Y] (S : Selection D n T)
    {F : Coefficients S.base (Fin (r+1))}
    (a : A.object ⟶ B.object) (b : B.object ⟶ AX.object)
    (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y)

def OnSlice (v : H r) (F : Coefficients S.base (Fin (r+1))) : Prop :=
  (∀ j p, p ∈ S.base j → ∀ d, A.Good (fun y => sliceCoeff F j y v d) p) ∧
  ∀ m : ℕ, ∃ (u : Fin S.count → X → H (r+1)) (W : Fin S.count → Opens X),
    S.main.AmbientType (m+1) u ∧ (∀ j, W j ≤ S.domain j) ∧
    (S.main.frames.along a b he).OfType (pullFirst b D.s) (m+1) (alongHead b u) ∧
    (∀ j y, a.val.base y ∈ FlatIdeal.pre b (W j) ↔ y ∈ S.base j) ∧
    (∀ j z, z ∈ FlatIdeal.pre b (W j) →
      let x := b.val.base z
      let y := ((S.main.chart j).toProd x).1
      let t := alongHead b u j z 0
      y ∈ S.base j ∧ B.Good (alongHead b u j) z ∧
      (t = 0 ↔ z ∈ Set.range a.val.base) ∧ u j x = t • ray v ∧
      components (pullFirst b D.s) (FlatIdeal.along b (D.frame (S.g j))) z 0 =
        t + ∑ d ∈ Finset.range m, sliceCoeff F j y v d * t^(d+2)) ∧
    ∀ d, m ≤ d → ∀ w, S.main.AmbientType (d+1) w → ∀ j y, y ∈ S.base j →
      IdealOrder a (a.val.base y) (m+2)
        (fun z => alongHead b u j z 0 - alongHead b w j z 0)

variable [CompactSpace Y] [ConnectedSpace Y]

theorem onSlice (v : H r) (hz : NoOtherZeros i D.s) (nt : NonTorsion i D.inv)
    (hf : Formal A S.main.changes.coordinates F) (hs : S.Solutions F)
    (hb : ∀ z : Z, b.val.base z ∈ locus D.s v) (hin : Function.Injective b.val.base) :
    S.OnSlice a b he v F := by
  refine ⟨fun _ _ hj d => sliceCoeff_good hf.hol hj v d,?_⟩
  intro m
  obtain ⟨u,W,hu,hw,htr,hg,ho⟩ := hs m
  refine ⟨u,W,hu,hw,((S.main.ofType_iff _ _).mpr hu).along a b he,?_,?_,
    fun d hd w h j y hj => order_along he (ho d hd w h j y hj 0)⟩
  · intro j y
    change b.val.base (a.val.base y) ∈ W j ↔ _
    rw [he,htr]
  · intro j z hzw
    let x : X := b.val.base z
    let y := ((S.main.chart j).toProd x).1
    have hx : x ∈ W j := hzw
    have hG : x ∈ D.G (S.g j) :=
      ((S.prod j).extension_le ((S.prod j).domain_extension (S.width j) (hw j hx))).1
    obtain ⟨hgood,hzero,hy,hu',_⟩ := hg j x hx
    have eq : truncated F m j y (u j x) = components D.s (D.frame (S.g j)) x := hu'
    have hu0 : truncated F m j y (u j x) = 0 → u j x = 0 :=
      fun h => hzero.mpr (hz x _ _ hG (eq.symm.trans h))
    have hline := (mem_locus D.s v (D.frame (S.g j)) hG).mp (hb z)
    have hr : u j x = u j x 0 • ray v := by
      apply (on_ray v _).mp
      intro k
      apply S.main.inverse_linear S.middle_cov nt hf m hy _ _ _ _ hu0
      rw [eq]
      exact hline k
    refine ⟨hy,head_good b hgood,?_,hr,?_⟩
    · change u j x 0 = 0 ↔ _
      constructor
      · intro h
        rw [h,zero_smul] at hr
        obtain ⟨q,hq⟩ := hzero.mp hr
        exact ⟨q,hin ((he q).trans hq)⟩
      rintro ⟨q,hq⟩
      exact congrFun (hzero.mpr ⟨q,(he q).symm.trans (congrArg b.val.base hq)⟩) 0
    · refine (first_eval b D.s (D.frame (S.g j)) (z := z) hG 0).trans ?_
      refine (congrFun eq.symm 0).trans ?_
      exact (congrArg (fun w => truncated F m j y w 0) hr).trans
        (truncated_slice F m j y v (u j x 0))

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.onSlice
