import Corollary13Curve
import DPDivideFrame

/-! # Example 2.1. The chosen member in dimension two is a smooth anticanonical curve -/
open CategoryTheory TopologicalSpace Filter Set
open scoped Topology Classical ContDiff
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open HolBundle AnalyticGeometry PointBlowup
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7300
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 175000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Surface
noncomputable section

open Descent Descent.Frame Opposite KT3.CI.DP.Down KodairaEmbedding
variable {T : Stage} (b : T.A.Pure 2) (s : Fin 1 → sec T.L.sheaf ⊤)

theorem anticanonical_line
    (he : -Line.cl (Tangent.canonical b) = (1 : ℕ) • Line.cl T.L) :
    HolBundle.Isomorphic (Line.dual (Tangent.canonical b)) T.L := by
  apply (Line.eq_iff _ _).mp
  rw [Line.dual_class,he,one_smul]

theorem curve_eq : partialZero s 0 = Strict.zeroSet s 0 := by
  ext x
  refine ⟨fun h => h 0 le_rfl,?_⟩
  intro h i _
  rwa [show i = 0 by omega]

/-- In the given surface an anticanonical section vanishes transversely
along the curve, and has no other zero. -/
def AnticanonicalCurve (C : Set T.X) : Prop :=
  ConnectedSpace C ∧ (∃ H : IsSubmanifold T.A C, H.atlas.Pure 1) ∧
    ∃ t : Fin 1 → sec (Line.dual (Tangent.canonical b)).sheaf ⊤,
      Strict.zeroSet t 0 = C ∧ ∀ x ∈ C, ∃ (W : Opens T.X)
        (a : Frame (Line.dual (Tangent.canonical b)).sheaf W), x ∈ W ∧
        Function.Surjective (fderiv ℂ (components t a ∘ (b.coord x).symm) (b.coord x x))

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

theorem anticanonical_curve {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (1 : ℕ) • Line.cl T.L)
    (ht : FullRank s b) : AnticanonicalCurve (T := T) b (Strict.zeroSet s 0) := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  let K := Line.dual (Tangent.canonical b)
  obtain ⟨E⟩ := (class_eq_iff K.rank T.L.rank).mp
    ((Line.eq_iff _ _).mpr (anticanonical_line b he))
  let t : Fin 1 → sec K.sheaf ⊤ := fun j => E.inv.val.app (op ⊤) (s j)
  have hv {W : Opens T.X} (a : Frame T.L.sheaf W) :
      components t (CLPT.BundleFrame.move E a) = components s a := by
    funext x j
    have heq : E.hom.val.app (op ⊤) (t j) = s j :=
      congrArg (fun f => f.val.app (op ⊤) (s j)) E.inv_hom_id
    unfold components
    apply congrArg (fun v : T.A.Ring W => Atlas.extend v x)
    change val a le_rfl (E.hom.val.app (op W) (resM le_top (t j))) = _
    rw [← CLPT.res_apply,heq]
    rfl
  refine ⟨?_,?_,t,?_,?_⟩
  · rw [← curve_eq]
    exact ht.connected g hg 0
  · rw [← curve_eq]
    exact ht.submanifold 0
  · ext x
    obtain ⟨W,hx,⟨a⟩⟩ := slice_frame T.L.rank x
    rw [Strict.zero_iff t (CLPT.BundleFrame.move E a) hx,
      Strict.zero_iff s a hx,hv]
  · intro x hx
    rw [← curve_eq] at hx
    obtain ⟨W,a,hw,ha⟩ := ht 0 x hx
    refine ⟨W,CLPT.BundleFrame.move E a,hw,?_⟩
    have hs : suffix s 0 = s := by
      funext j
      rw [show j = 0 by omega,suffix_initial]
    rw [hv,← hs]
    exact ha

end
end KT3.CI.DP.Surface
#print axioms KT3.CI.DP.Surface.anticanonical_line
#print axioms KT3.CI.DP.Surface.curve_eq
#print axioms KT3.CI.DP.Surface.anticanonical_curve
