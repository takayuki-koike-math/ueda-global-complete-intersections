import DPKPEffectiveSections

/-! # §2.2. Nonzero sections give a nonzero product on the connected surface -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open KodairaEmbedding HolBundle.Presentation

open RankDescent (pureTensor)
open scoped TensorProduct

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X]

omit [CompactSpace T.X] in
private theorem no_product_zero (L M : HolBundle.Object T.A 1)
    (s : sec L.sheaf ⊤) (hs : s ≠ 0) (t : sec M.sheaf ⊤) (ht : t ≠ 0)
    (hz : ∀ x : T.X, DP.ev L s x ⊗ₜ[ℂ] DP.ev M t x = 0) : False := by
  apply hs
  apply (L.data.fromSheaf ⊤).injective
  rw [map_zero]
  apply Subtype.ext
  funext x
  let u := L.data.fromSheaf ⊤ s
  change KodairaEmbedding.ev L x.val u = 0
  by_contra hne
  obtain ⟨j,hj⟩ := L.data.cover x.val
  let e := L.data.localFrame j
  have hv : evalFrame L e x.val u ≠ 0 := mt (eval_zero_iff L e hj u).mp hne
  have hn : ∀ᶠ y in 𝓝 x.val, KodairaEmbedding.ev L y u ≠ 0 := by
    filter_upwards [(eval_good L e u hj).continuousAt.eventually_ne hv,
      (L.data.U j).isOpen.eventually_mem hj] with y hy hy'
    exact mt (eval_zero_iff L e hy' u).mpr hy
  obtain ⟨W,hh,ho,hx⟩ := mem_nhds_iff.mp hn
  let U : Opens T.X := ⟨W,ho⟩
  apply ht
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  obtain ⟨c⟩ := (Framing.frames_iff (M := M.sheaf)).mpr M.rank
  apply identity_of_restriction T.A.manifold c t U x.val hx
  apply (M.data.fromSheaf U).injective
  rw [map_zero]
  apply Subtype.ext
  funext y
  change DP.ev M t y.val = 0
  have hn' : DP.ev L s y.val ≠ 0 := hh y.property
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hn'
  let P := (TensorProduct.lid ℂ (M.V y.val)).toLinearMap.comp
    (TensorProduct.map f (LinearMap.id : M.V y.val →ₗ[ℂ] M.V y.val))
  have he : f (DP.ev L s y.val) • DP.ev M t y.val = 0 :=
    (congrArg P (hz y.val)).trans (map_zero P)
  exact (smul_eq_zero.mp he).resolve_left hf

theorem hZero_add (D E : Picard.Classes T.A.object)
    (hd : 0 < hZero T.A.object D) (hf : 0 < hZero T.A.object E) :
    0 < hZero T.A.object (D + E) := by
  obtain ⟨L,rfl⟩ := effective_rep D
  obtain ⟨M,rfl⟩ := effective_rep E
  obtain ⟨s,hs⟩ := effective_section L hd
  obtain ⟨t,ht⟩ := effective_section M hf
  let P := Line.tensor L M
  let w : sec P.sheaf ⊤ := (Tensor.iso L.data M.data).hom.val.app (op ⊤) (pureTensor s t)
  have hw : P.data.fromSheaf ⊤ w ≠ 0 := by
    intro hz
    apply no_product_zero L M s hs t ht
    intro x
    have he : KodairaEmbedding.ev P x (P.data.fromSheaf ⊤ w) =
        DP.ev L s x ⊗ₜ[ℂ] DP.ev M t x := Tensor.iso_pure L.data M.data s t ⟨x,True.intro⟩
    rw [← he,hz,map_zero]
  let _ := finite_global P
  have : Nontrivial (Global P) := ⟨_,_,hw⟩
  rw [← Line.tensor_class,sections_dimension]
  exact Module.finrank_pos

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.hZero_add
