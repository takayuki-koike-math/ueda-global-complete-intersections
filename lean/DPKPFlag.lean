import DPKPFlagStep
import DPConnectFlag
import DPLowerJacobianRank
import DPLowerFromMembers
import DPSelectedNumber

/-! # §2.1. The degree-one base point from full-rank partial intersections -/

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

open KodairaEmbedding

variable {r : ℕ} {T : Stage}

private theorem point_at_top {Z : Stage} {i : Z.A.object ⟶ T.A.object}
    (h : TopId T Z i) (bz : Z.A.Pure (r+2)) (bt : T.A.Pure (r+2))
    (hp : PointCondition bz) : PointCondition bt := by
  cases h
  exact hp

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- For a full-rank tuple, connectedness and transversality give the smooth
flag. Its top stage is the given polarized manifold. -/
theorem point_of_fullRank (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)
    (t : Fin (r+1) → sec T.L.sheaf ⊤) (h : FullRank t b) : PointCondition b := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  let hc := h.connected g hg
  let P := h.selected hc
  let J := Fin.last (r+1)
  let : ∀ j, T2Space (P.level b j).X := fun j => (P.row b j).t2
  let : ∀ j, CompactSpace (P.level b j).X := fun j => (P.row b j).compact
  let : ∀ j, SecondCountableTopology (P.level b j).X := fun j => (P.row b j).countable
  let : ∀ j, ConnectedSpace (P.level b j).X := fun j => (P.row b j).connected
  have hz := P.top_id b
  obtain ⟨a,ha⟩ := hz.transfer (fun Y _ => ∃ u : Y.L.data.Metric, u.IsPositive)
    (P.row b J).b b ⟨g,hg⟩
  have hk := hz.transfer (fun Y e =>
    -Line.cl (Tangent.canonical e) = (r+1) • Line.cl Y.L) (P.row b J).b b he
  have hn := (TopId.number (Z := P.level b J) b hz (P.row b J).b).trans hd
  apply point_at_top hz (P.row b J).b b
  exact point_of_flag (P.level b) (P.cuts b (h.transverse hc))
    (fun j => (P.row b j).b) a ha hk hn

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.point_of_fullRank
