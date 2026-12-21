import CIEquations

/-! # Transferring an actual system and comparing its ambient germs on each mixed overlap -/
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
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] [NeZero r]
    (P : Cover D n U) (E : D.Reframe) (Q : Cover E.atlas n V)
    (hi : ClosedEmbedding.Presentation i) {u : K → X → H r} {m : ℕ}

include hi in
omit [NeZero r] in
theorem move_ambient {a : K} (hj : p ∈ U j) (ha : p ∈ V a)
    {v : System J (Fin r) Y} (h :
      InPower A p (fun q => P.move E Q j a (Q.toLocal u a) q.1 q.2 - v j q.1 q.2) (m+2)) :
    ∀ l, IdealOrder i (i.val.base p) (m+2)
      (fun x => P.scale E Q j a p * u a x l - P.toAmbient v j x l) := by
  intro l
  obtain ⟨W,hw,s,he,hs⟩ := ((P.chart j).push_ideal hi hj _ _).mp h l
  refine ⟨W,hw,s,EventuallyEq.trans ?_ he,hs⟩
  have ht : Tendsto (fun x => ((P.chart j).toProd x).1) (𝓝 (i.val.base p)) (𝓝 p) :=
    continuousAt_fst.tendsto.comp ((P.chart j).to_tendsto hj)
  filter_upwards [(P.chart j).from_to hj,(Q.chart a).from_to ha,
    ht.eventually (P.scale_const E Q hj ha)] with x hx hx' hscale
  change P.scale E Q j a p * u a x l - P.toAmbient v j x l =
    P.scale E Q j a ((P.chart j).toProd x).1 *
      u a ((Q.chart a).fromProd ((Q.chart a).toProd
        ((P.chart j).fromProd ((P.chart j).toProd x)))) l - P.toAmbient v j x l
  rw [hscale,hx,hx']

include hi in
theorem ambient_transfer (cov : iSup V = ⊤) (hu : Q.AmbientType (m+1) u) :
    ∃ v, P.AmbientType (m+1) v ∧ ∀ j a p, p ∈ U j → p ∈ V a → ∀ l,
      IdealOrder i (i.val.base p) (m+2)
        (fun x => P.scale E Q j a p * u a x l - v j x l) := by
  obtain ⟨v,hv,he⟩ := P.mixed_transfer E Q cov (Q.to_local_type hi hu)
  exact ⟨_,P.to_ambient_type hi hv,fun j a p hj ha =>
    P.move_ambient E Q hi hj ha (he j a p hj ha)⟩

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.move_ambient
#print axioms KT3.CI.Cover.ambient_transfer
