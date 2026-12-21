import CIMixedCompose

/-! # Finite and infinite type are independent of the chosen product cover and flat frames -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.VectorJet
open ANNS.ChapterIII.ComplexTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r m : ℕ}
    {D : LineAtlas i r} {p : Y}

def LineAtlas.Reframe.reverse (E : D.Reframe) : E.atlas.Reframe :=
  ⟨D.G,D.frame,D.center,D.unit⟩

namespace Cover
variable {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    (P : Cover D n U) (E : D.Reframe) (Q : Cover E.atlas n V) {j k : J} {a b : K}
    {x y : PatchMap (Fin r) Y}

variable [CompactSpace Y] [ConnectedSpace Y] [NeZero r] {u : System K (Fin r) Y}

/-- The given and resulting systems have the same jet on every mixed overlap. -/
theorem mixed_transfer (cov : iSup V = ⊤) (hu : IdealType A Q.changes.coordinates m u) :
    ∃ v, IdealType A P.changes.coordinates m v ∧ ∀ j a p, p ∈ U j → p ∈ V a →
      InPower A p (fun q => P.move E Q j a (u a) q.1 q.2 - v j q.1 q.2) (m+2) := by
  have ht := (ideal_type_iff Q.changes.hol).mp hu
  have one (j : J) : ∃ z, Tangent A (U j) z ∧
      ∀ a p, p ∈ U j → p ∈ V a → Near (P.move E Q j a (u a)) z p m := by
    refine glue_jet cov _ (fun a => P.move_tangent E Q j a (ht.tangent a)) ?_
    intro a b p hj ha hb
    have h : Near (transport Q.changes a b (u b)) (u a) p m :=
      (near_iff Q.changes ha hb).mpr (ht.glue a b p ha hb)
    exact (P.move_near E Q hj ha h).symm.trans (P.move_right E Q hj ha hb _ _)
  choose v hv he using one
  refine ⟨v,(ideal_type_iff P.changes.hol).mpr ⟨hv,?_⟩,?_⟩
  · intro j k p hj hk
    obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (show p ∈ iSup V by rw [cov]; trivial)
    apply (near_iff P.changes hj hk).mp
    exact ((he k a p hk ha).map P.changes hj hk).symm.trans
      ((P.move_left E Q hj hk ha _ _).trans (he j a p hj ha))
  · intro j a p hj ha
    have hr : Regular A (fun y z => P.move E Q j a (u a) y z - v j y z) p :=
      AnalyticAt.sub (P.move_regular E Q hj ha (ht.tangent a p ha).1) (hv j p hj).1
    exact (power_iff hr _).mpr (he j a p hj ha)

theorem mixed_type_iff (cov : iSup U = ⊤) (cov' : iSup V = ⊤) (m : ℕ) :
    (∃ u, IdealType A P.changes.coordinates m u) ↔
      ∃ v, IdealType A Q.changes.coordinates m v := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv,-⟩ := Q.mixed_transfer E.reverse P cov hu
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,hu,-⟩ := P.mixed_transfer E Q cov' hv
    exact ⟨u,hu⟩

theorem mixed_infinite_iff (cov : iSup U = ⊤) (cov' : iSup V = ⊤) :
    IdealInfinite A P.changes.coordinates ↔ IdealInfinite A Q.changes.coordinates :=
  forall_congr' (P.mixed_type_iff E Q cov cov')

theorem type_iff_of_sections {F : LineAtlas i r} (R : Cover F n V)
    (h : D.M = F.M) (hs : HEq D.s F.s) (cov : iSup U = ⊤) (cov' : iSup V = ⊤) (m : ℕ) :
    (∃ u, IdealType A P.changes.coordinates m u) ↔
      ∃ v, IdealType A R.changes.coordinates m v := by
  obtain ⟨B,rfl⟩ := LineAtlas.Reframe.represent F h hs
  exact P.mixed_type_iff B R cov cov' m

theorem infinite_iff_of_sections {F : LineAtlas i r} (R : Cover F n V)
    (h : D.M = F.M) (hs : HEq D.s F.s) (cov : iSup U = ⊤) (cov' : iSup V = ⊤) :
    IdealInfinite A P.changes.coordinates ↔ IdealInfinite A R.changes.coordinates :=
  forall_congr' (P.type_iff_of_sections R h hs cov cov')

end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.mixed_transfer
#print axioms KT3.CI.Cover.mixed_type_iff
#print axioms KT3.CI.Cover.mixed_infinite_iff
#print axioms KT3.CI.Cover.type_iff_of_sections
#print axioms KT3.CI.Cover.infinite_iff_of_sections
