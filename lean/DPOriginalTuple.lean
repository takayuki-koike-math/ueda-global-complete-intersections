import DPSelected

/-! # Using the original tuple of sections on the smooth flag -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

namespace Down

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} (P : Selected s) (b : T.A.Pure (r+2))

omit [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X] in
theorem TopId.transport_tuple {Z : Stage} {f : Z.A.object ⟶ T.A.object} (h : TopId T Z f)
    {Y : TopCat.{0}} {A : Atlas Y} (i : A.object ⟶ Z.A.object) (j : A.object ⟶ T.A.object)
    (e : i ≫ f = j) (bt : T.A.Pure (1+(r+1))) (bz : Z.A.Pure (1+(r+1)))
    (tr : IsTransverse j bt s) (hz : NoOtherZeros j s) :
    ∃ t : Fin (r+1) → sec Z.L.sheaf ⊤, IsTransverse i bz t ∧ NoOtherZeros i t := by
  cases h
  rw [Category.comp_id] at e
  subst j
  exact ⟨s,tr,hz⟩

theorem Selected.no_extra : NoOtherZeros (P.row b 0).incl s := by
  intro x U a hx hz
  change x ∈ Set.range (show (P.row b 0).V.X → T.X from (P.row b 0).incl.val.base)
  rw [(P.row b 0).image_eq]
  exact fun j _ => (Strict.zero_iff s a hx j).mpr (congrFun hz j)

theorem Selected.with_original (tr : P.Transverse b)
    (bt : T.A.Pure (1+(r+1))) (ht : IsTransverse (P.row b 0).incl bt s)
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)
    (q : T.X) (hq : ∀ j, q ∈ Strict.zeroSet s j)
    (d : Center T.A q (r+1)) :
    ∃ g : (inverseCanonical (d.pure b)).data.Metric,
      ∀ x, (centralCurvature g (d.pure b) x).PosSemidef := by
  let V := P.level b
  let B := fun j => (P.row b j).b
  let C := P.cuts b tr
  let J := Fin.last (r+1)
  let : ∀ j, T2Space (V j).X := fun j => (P.row b j).t2
  let : ∀ j, CompactSpace (V j).X := fun j => (P.row b j).compact
  let : SecondCountableTopology (V 0).X := (P.row b 0).countable
  let : ConnectedSpace (V 0).X := (P.row b 0).connected
  let : ConnectedSpace (V (Fin.last (r+1))).X := (P.row b J).connected
  have hz := P.top_id b
  obtain ⟨p,hp'⟩ := P.point b tr q hq
  have hv := hz.transfer (fun Y _ => VeryAmple (Line.power Y.L m)) (B J) b hp
  have hk := hz.transfer (fun Y a =>
    -Line.cl (Tangent.canonical a) = (r+1) • Line.cl Y.L) (B J) b he
  have bz : (V J).A.Pure (1+(r+1)) := by
    rw [Nat.add_comm 1 (r+1)]
    exact B J
  obtain ⟨t,ht',hz'⟩ := hz.transport_tuple (curve V C) (P.row b 0).incl
    (P.curve_eq b tr) bt bz ht (P.no_extra b)
  apply hz.conclusion (B J) b ((curve V C).val.base p) q hp' _ d
  intro d'
  let a := prescribe V C B p d'
  have hh := from_downstairs V C B hm hv hk (P.degree_one b tr hd) p a
    (metrics V C B hm hv p a) bz ht' hz'
  rw [show top V C p a = d' from prescribe_top V C B p d'] at hh
  exact hh (d'.pure (B J))

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.TopId.transport_tuple
#print axioms KT3.CI.DP.Down.Selected.no_extra
#print axioms KT3.CI.DP.Down.Selected.with_original
