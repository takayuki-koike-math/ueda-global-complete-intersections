import DolbeaultExt
import ClosedImageComparison
import ResidueCohomology

/-! # Locally divisible Dolbeault forms along a closed embedding -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open LocalDeRham Ringed ANNS.NonnegativeCohomology
open KT3.CanonicalDual
open scoped ContDiff
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n r s k : ℕ}
    {M L : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E : HolBundle.Object AX r} {T : HolBundle.Object AX k} {F : HolBundle.Object A s}
    {b : AX.Pure m} {c : A.Pure n} {i : A.object ⟶ AX.object}
    (hi : ClosedEmbedding.Presentation i)
    {ι : Serre.twist b M ⟶ Serre.twist b L}
    {p : Serre.twist b L ⟶ ImageComparison.direct i (Serre.twist c N)}
    {z : ι ≫ p = 0} (hs : (ShortComplex.mk ι p z).ShortExact)
    {e : M ≅ E.sheaf} {t : L ≅ T.sheaf} {u : N ≅ F.sheaf}

structure Sequence (i : A.object ⟶ AX.object)
    (e : M ≅ E.sheaf) (t : L ≅ T.sheaf) (u : N ≅ F.sheaf)
    (ι : Serre.twist b M ⟶ Serre.twist b L)
    (p : Serre.twist b L ⟶ ImageComparison.direct i (Serre.twist c N)) where
  incl : FormMap (𝟙 X) b b E T
  res : FormMap i.val.base b c T F
  incl_hol : incl.OnHolomorphic e t ((Underlying.forgetAb _).map ι)
  res_hol : res.OnHolomorphic t u ((Underlying.forgetAb _).map p)
  comp : ∀ q U a, res.onOpen q U (incl.onOpen q U a) = 0


/-- Divisibility in the middle complex can be verified locally. Unlike mere
vanishing on Y this condition asks for smooth quotients by the local equation. -/
def FormMap.Divisible (P : FormMap (𝟙 X) b b E T)
    {d : ℕ} (y : (dualPresentation T).Form ⊤ m d) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ w : (dualPresentation E).Form U m d,
    P.onOpen d U w = (dualPresentation T).restrictForm m d le_top y

theorem FormMap.of_local (P : FormMap (𝟙 X) b b E T) {d : ℕ}
    (inj : ∀ U, Function.Injective (P.onOpen d U))
    (y : (dualPresentation T).Form ⊤ m d) (h : P.Divisible y) :
    ∃! w : (dualPresentation E).Form ⊤ m d, P.onOpen d ⊤ w = y := by
  let D := dualPresentation E
  let B := dualPresentation T
  choose U hU using h
  choose s hs using fun x => (hU x).2
  have hx (x : X) : x ∈ U x := (hU x).1
  have hu : ⊤ ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  have agree : Form.Agrees U s := by
    intro i j
    apply inj
    rw [P.res, P.res, hs, hs]
    rfl
  obtain ⟨v,hv,_⟩ := Form.glue U s agree
  let w := D.restrictForm m d hu v
  have hw (x : X) : D.restrictForm m d (show U x ≤ ⊤ from le_top) w = s x := hv x
  have he (x : X) : B.restrictForm m d (show U x ≤ ⊤ from le_top) (P.onOpen d ⊤ w) =
      B.restrictForm m d le_top y := by
    exact (P.res d (show U x ≤ ⊤ from le_top) w).symm.trans
      ((congrArg (P.onOpen d (U x)) (hw x)).trans (hs x))
  have hw' : P.onOpen d ⊤ w = y := by
    apply Form.point_ext
    intro a x ha _ j
    exact (Form.point_restrict (P.onOpen d ⊤ w) a le_top ha (hx x) j).symm.trans
      ((congrArg (fun t : B.Form (U x) m d => Form.point t a x j) (he x)).trans
        (Form.point_restrict y a le_top ha (hx x) j))
  exact ⟨w,hw',fun _ hz => inj ⊤ (hz.trans hw'.symm)⟩

variable (R : Sequence (b := b) (c := c) i e t u ι p)

/-- Injectivity is only used one degree above the candidate, to prove closedness. -/
theorem Sequence.closed (q : ℕ)
    (inj : Function.Injective (R.incl.onOpen (q+1+1) ⊤))
    (a : (dualPresentation T).Form ⊤ m q)
    (w : (dualPresentation E).Form ⊤ m (q+1))
    (hw : R.incl.onOpen (q+1) ⊤ w = (dualPresentation T).dbar ⊤ m q a) :
    (dualPresentation E).dbar ⊤ m (q+1) w = 0 := by
  apply inj
  rw [map_zero, R.incl.comm, hw]
  exact (dualPresentation T).dbar_square a

end
end KT3.DolbeaultExt

#print axioms KT3.DolbeaultExt.FormMap.of_local
#print axioms KT3.DolbeaultExt.Sequence.closed
