import DPKPHighBertini
import DPConnectCut

/-! # §2.2. Smooth connected divisors at every sufficiently large power -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down.Bertini

variable {T : Stage} {n : ℕ}

variable [T2Space T.X] [CompactSpace T.X] [ConnectedSpace T.X] [SecondCountableTopology T.X]

theorem interpolating_cut (b : T.A.Pure (n+2)) (g : T.L.data.Metric)
    (hg : g.IsPositive) (h : Interpolates T.L) :
    ∃ S : Stage, ∃ _C : Cut S T (n+1),
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X := by
  obtain ⟨t,ht⟩ := interpolating_regular b h
  let s := fun _ : Fin 1 => t
  let Z := Strict.zeroSet s 0
  have hZ {W : Opens T.X} (a : Frame T.L.sheaf W) {y : T.X} (hy : y ∈ W) :
      y ∈ Z ↔ components s a y = 0 := by
    rw [show Z = Strict.zeroSet s 0 from rfl,Strict.zero_iff s a hy]
    exact ⟨fun e => funext fun j => (congrArg (components s a y)
      (Subsingleton.elim j 0)).trans e,fun e => congrFun e 0⟩
  have hj (p : Z) : ∃ (W : Opens T.X) (a : Frame T.L.sheaf W),
      p.val ∈ W ∧ components s a p.val = 0 ∧
      Function.Surjective (fderiv ℂ (components s a ∘ (b.coord p.val).symm)
        (b.coord p.val p.val)) := by
    obtain ⟨W,a,hw,ha⟩ := ht p.val
    have e := (hZ a hw).mp p.property
    exact ⟨W,a,hw,e,ha e⟩
  obtain ⟨H,hb⟩ := slice_submanifold (r := 1) (n := n+1) (S := Z) b rfl
    (Strict.zero_closed s 0) (by
      intro p
      obtain ⟨W,a,hw,_,hd⟩ := hj p
      refine ⟨components s a,components_good s a hw,?_,hd⟩
      filter_upwards [W.isOpen.eventually_mem hw] with y hy
      exact hZ a hy)
  let S : Stage := ⟨TopCat.of Z,H.atlas,T.L.data.pullObject H.inclusion⟩
  have hC : Nonempty (Cut S T (n+1)) := by
    refine ⟨⟨H.inclusionMap,H.presentation,inferInstance,inferInstance,hb,b,t,hj,?_,
      Adjunction.pull_class T.L H.inclusion⟩⟩
    intro x W a hw he
    exact ⟨⟨x,(hZ a hw).mpr he⟩,rfl⟩
  exact ⟨S,hC.some,inferInstanceAs (T2Space Z),isCompact_iff_compactSpace.mp H.closed.isCompact,
    inferInstanceAs (SecondCountableTopology Z),hC.some.connected g hg⟩

/-- The flag used to compute Euler differences is taken in high powers.
No information about base points of the original polarization enters. -/
theorem high_cut (b : T.A.Pure (n+2)) (g : T.L.data.Metric) (hg : g.IsPositive) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ S : Stage, ∃ _C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) (n+1),
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X := by
  obtain ⟨d,hd⟩ := formula_191 T.L g hg
  refine ⟨d+1,fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    exact interpolating_cut (T := ⟨T.X,T.A,Line.power T.L (k+1)⟩) b _
      (power_positive T.L g hg k) (hd _ (by omega))

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.interpolating_cut
#print axioms KT3.CI.DP.Hilbert.high_cut
