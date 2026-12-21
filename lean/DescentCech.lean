import ScalarDegreeSign
import PotentialTurns
import KahlerPullback
import ANNS.ChapterIII.KazamaPluriForms

/-! # Scalar real potentials as the degree-zero cochain of the Dolbeault resolution -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open ANNS.ChapterIII.UedaEstimate.Cech
open LocalDeRham
open scoped ContDiff Classical
open AnalyticGeometry.Picard (reals)
open ANNS.ChapterIII.Kazama.Potentials
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

namespace KT3.HodgeGauge
open KT3.DolbeaultPull
noncomputable section

variable {Y : TopCat.{0}}
    {A : Atlas Y} {n : ℕ} (b : A.Pure n)
    {J : Type} {O : J → Opens Y}

theorem represents_turn {U : Opens Y} (d : AnalyticGeometry.Picard.Constants A.object ℝ U)
    {f : Y → ℂ} (hf : ∀ x : U, f x = (d.val x : ℂ)) :
    Represents (encodeFunction (AX := A) U ((reals A.object).hom.app (op U) d)) f := by
  intro a ha x hx
  let u := (reals A.object).hom.app (op U) d
  have hv := KahlerOne.read_function (AX := A) U u a hx (ha hx)
  rw [DolbeaultPull.read,Form.point_eq _ (standard a) ha hx] at hv
  refine hv.trans (congrArg (fun c : ℂ => c • (1 : Bidegree.Alg a.dim)) ?_)
  exact ((Atlas.value (A := A) (W := U) u ⟨x,ha hx⟩).symm.trans
    (AnalyticGeometry.Picard.constants_value A.object Complex.ofRealHom.toAddMonoidHom d
      ⟨x,ha hx⟩)).trans (hf ⟨x,ha hx⟩).symm

variable [T2Space Y] [CompactSpace Y]
    (D : LaurentFamily.Potential O)
    (z : ANNS.NonnegativeCohomology.cycles ((line A).dbar ⊤ 0) 1)
    (p : ∀ j, (line A).Form (O j) 0 0)

theorem descends_of_sections (hp : ∀ j, Represents (p j) (fun y => (D.p j y : ℂ)))
    (hd : ∀ j, (line A).dbar (O j) 0 0 (p j) = (line A).restrictForm 0 1 le_top z.val) :
    Descends b D.edge z := by
  let _ := b.charted
  let _ := b.real ∞
  let M := diagramA (line A) b 0
  have i (t : Fin 1 → J) : meet O t ≤ O (t 0) := fun _ hx => hx 0
  let c : CechSign.C (M.K.X 0) O 0 := fun t => cut (i t) (p (t 0))
  refine ⟨c,?_,?_⟩
  · funext t
    rw [d,coboundary_apply,Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,← sub_eq_add_neg]
    let u := (reals A.object).hom.app (op (meet O t)) (D.edge t)
    change cut (meet_le O (0 : Fin 2).succAbove t) (cut (i _) (p (t 1))) -
        cut (meet_le O (1 : Fin 2).succAbove t) (cut (i _) (p (t 0))) =
      M.value (U := meet O t) ((scalarIso b).inv.hom.app (op (meet O t)) u)
    rw [show M.value (U := meet O t) _ = _ from encodeFunction_eq b _ u]
    refine (((hp _).cut _).cut _).sub (((hp _).cut _).cut _) |>.unique ?_
    refine represents_turn (D.edge t) ?_
    intro x
    exact (Complex.ofReal_sub _ _).symm
  · rw [M.K_d]
    funext t
    exact congrArg (cut (i t)) (hd (t 0))

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.represents_turn
#print axioms KT3.HodgeGauge.descends_of_sections
