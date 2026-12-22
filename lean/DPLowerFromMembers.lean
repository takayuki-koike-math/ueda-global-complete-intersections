import DPFromCurveDegree
import DPLowerSelected

/-! # §2.1 and §5. The original general members and an arbitrary point on their curve -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
open CurveIndex
attribute [local instance] CurveIndex.carrierCompact
variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} (P : Selected s) (b : T.A.Pure (r+2))

open scoped ComplexOrder
open KodairaEmbedding PointBlowup HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion ANNS.ChapterIII.Ohsawa

omit [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X] in
theorem TopId.transfer {Z : Stage} {i : Z.A.object ⟶ T.A.object}
    (h : TopId T Z i) (F : ∀ Y : Stage, Y.A.Pure (r+2) → Prop)
    (bz : Z.A.Pure (r+2)) (bt : T.A.Pure (r+2)) (u : F T bt) : F Z bz := by
  cases h
  exact u

omit [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X] in
theorem TopId.conclusion {Z : Stage} [T2Space Z.X] {i : Z.A.object ⟶ T.A.object}
    (h : TopId T Z i) (bz : Z.A.Pure (r+2)) (bt : T.A.Pure (r+2))
    (p : Z.X) (q : T.X) (e : i.val.base p = q)
    (u : ∀ d : Center Z.A p (r+1), ∃ g : (inverseCanonical (d.pure bz)).data.Metric,
      ∀ x, (centralCurvature g (d.pure bz) x).PosSemidef)
    (d : Center T.A q (r+1)) :
    ∃ g : (inverseCanonical (d.pure bt)).data.Metric,
      ∀ x, (centralCurvature g (d.pure bt) x).PosSemidef := by
  cases h
  subst q
  exact u d

/-- The sections, the smooth connected transverse intersections and the
point are all specified in the original ambient manifold. The degree
in this version is that of the restriction to the common zero curve. -/
theorem from_members (tr : P.Transverse b) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : P.degree b = 1)
    (q : T.X) (hq : ∀ j, q ∈ Strict.zeroSet s j) (d : Center T.A q (r+1)) :
    ∃ g : (inverseCanonical (d.pure b)).data.Metric,
      ∀ x, (centralCurvature g (d.pure b) x).PosSemidef := by
  let J := Fin.last (r+1)
  let := (P.row b J).t2
  let := (P.row b J).connected
  let := (P.row b J).compact
  let := (P.row b 0).t2
  let := (P.row b 0).compact
  let := (P.row b 0).countable
  let := (P.row b 0).connected
  have hz := P.top_id b
  obtain ⟨p,hp'⟩ := P.point b tr q hq
  have hv := hz.transfer (fun Y _ => VeryAmple (Line.power Y.L m)) (P.row b J).b b hp
  have hk := hz.transfer (fun Y a =>
    -Line.cl (Tangent.canonical a) = (r+1) • Line.cl Y.L) (P.row b J).b b he
  exact hz.conclusion (P.row b J).b b ((curve (P.level b) (P.cuts b tr)).val.base p) q hp'
    (from_curve_degree (P.level b) (P.cuts b tr) (fun j => (P.row b j).b) hm hv hk hd p) d

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.TopId.transfer
#print axioms KT3.CI.DP.Down.TopId.conclusion
#print axioms KT3.CI.DP.Down.from_members
