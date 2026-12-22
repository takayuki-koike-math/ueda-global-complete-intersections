import DPVanishing

/-! # §2.4, Definition 2.3. Finite type for a global complete intersection

HasType quantifies over a fresh family of neighborhoods at each order.
The order used here is the exponent of the gluing ideal minus one.
-/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open AnalyticGeometry
open KT3.VectorJet
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace} {n r m l : ℕ}
    {s : Fin r → Frame.sec M ⊤}

/-- The obstruction is measured by the largest positive order for which
there is a system, allowing a different system at every order. -/
def FiniteTypeAt (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (s : Fin r → Frame.sec M ⊤) (m : ℕ) : Prop :=
  0 < m ∧ HasType i s m ∧ ∀ l : ℕ, 0 < l → HasType i s l → l ≤ m

def FiniteType (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (s : Fin r → Frame.sec M ⊤) : Prop :=
  ∃ m, FiniteTypeAt i s m

/-- Retain the same defining functions and use the inclusion of ideal powers. -/
theorem HasType.mono (h : HasType i s m) (hle : l ≤ m) : HasType i s l := by
  obtain ⟨J,U,cov,B,u,h₁,h₂⟩ := h
  refine ⟨J,U,cov,B,u,h₁,?_⟩
  intro j k p hj hk a
  obtain ⟨W,hw,f,hf,hg⟩ := h₂ j k p hj hk a
  exact ⟨W,hw,f,hf,Ideal.pow_le_pow_right (Nat.succ_le_succ hle) hg⟩

theorem finiteTypeAt_iff :
    FiniteTypeAt i s m ↔ 0 < m ∧ HasType i s m ∧ ¬ HasType i s (m+1) := by
  constructor
  · rintro ⟨hm,hs,h⟩
    exact ⟨hm,hs,fun ht => Nat.not_succ_le_self m (h _ (Nat.succ_pos m) ht)⟩
  · rintro ⟨hm,hs,h⟩
    exact ⟨hm,hs,fun _ _ ht => le_of_not_gt fun hl => h (ht.mono hl)⟩

theorem FiniteTypeAt.unique (hm : FiniteTypeAt i s m) (hl : FiniteTypeAt i s l) : m = l :=
  le_antisymm (hl.2.2 m hm.1 hm.2.1) (hm.2.2 l hl.1 hl.2.1)

theorem FiniteType.not_infinite (h : FiniteType i s) : ¬ InfiniteType i s := by
  obtain ⟨m,hm⟩ := h
  exact fun hi => (finiteTypeAt_iff.mp hm).2.2 (hi _ (Nat.succ_pos m))

theorem finite_of_not_infinite (h₁ : HasType i s 1) (h : ¬ InfiniteType i s) :
    FiniteType i s := by
  classical
  have H : ∃ k : ℕ, 0 < k ∧ ¬ HasType i s k := by
    by_contra none
    exact h fun k hk => Classical.byContradiction fun hs => none ⟨k,hk,hs⟩
  let k := Nat.find H
  have hk : 0 < k ∧ ¬ HasType i s k := Nat.find_spec H
  have hne : k ≠ 1 := fun e => hk.2 (e.symm ▸ h₁)
  have hp : 0 < k-1 := by omega
  refine ⟨k-1,finiteTypeAt_iff.mpr ⟨hp,?_,?_⟩⟩
  · by_contra hn
    exact Nat.find_min H (show k-1 < k by omega) ⟨hp,hn⟩
  · rw [Nat.sub_add_cancel hk.1]
    exact hk.2

variable [NeZero r]

/-- The criterion can be read on any of the chosen product covers.
The failure at the next order rules out systems on all covers. -/
theorem Cover.finiteTypeAt_iff [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y} (P : Cover D n U)
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (h : D.Transverse bx) (cov : iSup U = ⊤) (m : ℕ) :
    FiniteTypeAt i D.s (m+1) ↔
      (∃ u, P.AmbientType (m+1) u) ∧ ¬ ∃ u, P.AmbientType (m+2) u := by
  rw [KT3.CI.finiteTypeAt_iff,P.type_iff hi bx by' h cov m,
    P.type_iff hi bx by' h cov (m+1),and_iff_right (Nat.succ_pos m)]

variable [CompactSpace X] [T2Space X]

/-- The first order system comes from the transverse sections in the
adapted product charts. No correction coefficients are needed. -/
theorem type_one (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (n+r)) (by' : A.Pure n) (hM : Modules.Invertible M)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s) : HasType i s 1 := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  obtain ⟨S⟩ := coordinates_2_3 hi bx by' hM s flat tr (T := ⊤) (fun _ => trivial)
  obtain ⟨u,hu⟩ := DP.initial S.atlas.changes
  exact S.atlas.hasType S.outer_cov
    (S.atlas.to_ambient_type hi ((ideal_type_iff S.atlas.changes.hol).mpr hu))

/-- Definition 2.3 in the geometric setting of §2.3. -/
theorem definition_2_3 (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (n+r)) (by' : A.Pure n) (hM : Modules.Invertible M)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s) :
    (FiniteType i s ↔ ¬ InfiniteType i s) ∧
      (FiniteType i s ↔ ∃! m, 0 < m ∧ HasType i s m ∧ ¬ HasType i s (m+1)) := by
  refine ⟨⟨FiniteType.not_infinite,finite_of_not_infinite (type_one hi bx by' hM flat tr)⟩,?_⟩
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,finiteTypeAt_iff.mp hm,fun _ hl => (finiteTypeAt_iff.mpr hl).unique hm⟩
  · rintro ⟨m,hm,_⟩
    exact ⟨m,finiteTypeAt_iff.mpr hm⟩

end
end KT3.CI

#print axioms KT3.CI.HasType.mono
#print axioms KT3.CI.finiteTypeAt_iff
#print axioms KT3.CI.FiniteTypeAt.unique
#print axioms KT3.CI.FiniteType.not_infinite
#print axioms KT3.CI.finite_of_not_infinite
#print axioms KT3.CI.Cover.finiteTypeAt_iff
#print axioms KT3.CI.type_one
#print axioms KT3.CI.definition_2_3
