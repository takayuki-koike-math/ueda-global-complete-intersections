import IdealProduct
import AxisIdealDiscs

/-! # The radii and the quadratic transition equation on the selected cover -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.LocalChoice
open IdealSequence SerreRestriction StepTwo DivisorSystem CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {p : Y} {G T : Opens X}
    {b : Descent.Frame (sheaf i) G}

open ResidueStalks
namespace Selection
variable (D : Selection i n T)

open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison Asymptotics
attribute [local instance] OrderedCech.has_ext
variable [T2Space Y]

theorem phases :
    ∃! N : Edges D.U Torus, Cech.Closed N ∧
      ∀ j k y, y ∈ D.U j → y ∈ D.U k →
        (fun x => transition N j k y * D.product.w k x - D.product.w j x)
          =O[𝓝[{x | D.product.w j x ≠ 0}] (show X from i.val.base y)]
            (fun x => D.product.w j x ^ 2) :=
  D.product.unique_order D.cover D.unitFrames

theorem quadratic (N : Edges D.U Torus) (hn : D.product.Normalized N)
    (j k : Fin D.m) (y : Y) (hj : y ∈ D.U j) (hk : y ∈ D.U k) :
    ∃ u : X → ℂ, AX.Good u (i.val.base y) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base y),
        transition N j k y * D.product.w k x - D.product.w j x = D.product.w j x ^ 2 * u x := by
  have ht : transition N j k y ≠ 0 := norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  exact D.product.quadratic_at D.unitFrames hj hk (t := transition N j k y)
    (by rw [hn j k y hj hk,mul_inv_cancel₀ ht])

abbrev V (j : Fin D.m) : Set Y := D.inner j

theorem radii [CompactSpace Y] :
    ∃ R ρ₀ : ℝ, 0 < R ∧ R < D.R ∧ D.product.OverlapDiscs D.V R ∧
      0 < ρ₀ ∧ ρ₀ < min R ((1/2 : ℝ)*R) := by
  obtain ⟨R,hR,hle,hd⟩ :=
    D.product.overlap_discs D.extension D.pos D.hasProducts D.unitFrames
  have hp : 0 < min R ((1/2 : ℝ)*R) := lt_min hR (by positivity)
  exact ⟨R,_,hR,hle,hd,half_pos hp,half_lt_self hp⟩

end Selection

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.Selection.phases
#print axioms KT3.LocalChoice.Selection.quadratic
#print axioms KT3.LocalChoice.Selection.radii
