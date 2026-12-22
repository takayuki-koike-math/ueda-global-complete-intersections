import DPBertiniPoint
import ANNS.ChapterIII.CurveSmallDegree

/-! # §2.2. The zero divisor of a nonzero section in degree one -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

variable {T : Stage} [T2Space T.X] [SecondCountableTopology T.X]
    [CompactSpace T.X] [ConnectedSpace T.X] (b : T.A.Pure 1)

open HolBundle.Presentation HolBundle.Presentation.Hodge KodairaEmbedding

theorem elliptic_sections (hg : genus T.A = 1) (hd : algebraicDegree b (Line.cl T.L) = 1) :
    ∃ s : Fin 1 → sec T.L.sheaf ⊤, Complete s := by
  apply Hilbert.sections_of_finrank
  rw [← sections_dimension T.L]
  have e := linear_system b (Line.cl T.L) (by rw [hd,hg]; norm_num)
  rw [hd,hg] at e
  omega

theorem mass_one_single (D : Weil.Divisor T.A.object) (he : Weil.Effective D)
    (hd : algebraicDegree b (lineOf T.A.manifold D) = 1) :
    ∃ x : T.X, D = single (point T.A.manifold (T.A.pure_iff.mpr b) x) := by
  have h : ∃ P, D.val P ≠ 0 := by
    by_contra! hn
    have e : D = 0 := Weil.ext fun P => hn P
    rw [e,map_zero,map_zero] at hd
    contradiction
  obtain ⟨P,hp⟩ := h
  obtain ⟨x,rfl⟩ := point_surj T.A.manifold (T.A.pure_iff.mpr b) P
  refine ⟨x,sub_eq_zero.mp (effective_zero b _ ?_ ?_)⟩
  · intro Q
    change D.val Q - (single _).val Q ≥ 0
    rw [single_apply]
    split
    · subst Q
      exact sub_nonneg.mpr (Int.add_one_le_of_lt (lt_of_le_of_ne (he _) (Ne.symm hp)))
    rw [sub_zero]
    exact he Q
  rw [map_sub,map_sub,hd,value_one,sub_self]

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.elliptic_sections
#print axioms KT3.CI.DP.Down.Bertini.mass_one_single
