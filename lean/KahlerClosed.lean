import ANNS.ChapterIII.DeRhamRepresentatives

/-!
# Lemma 4.3. Closedness of global holomorphic forms on a compact Kähler manifold

In antiholomorphic degree zero there are no boundaries. Hence the Kähler
harmonic representative provided by ANNS III.2.126 is the original cycle.
This argument also applies to forms with coefficients in a unitary flat bundle.
-/

open CategoryTheory TopologicalSpace Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 65000

namespace KT3.KahlerClosed
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {r n p : ℕ} {b : A.Pure n} (g : Fundamental.Metric b)
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (u : P.IsUnitaryFlat)

/-- A Dolbeault cycle in degree zero is already the chosen representative. -/
theorem representative_eq (α : cycles (P.dbar ⊤ p) 0) :
    DeRham.representative g u p 0 (DeRham.dolClass P p 0 α) = α :=
  congrArg (zeroEquiv (P.dbar ⊤ p) (fun _ w => P.dbar_square w))
    (DeRham.represent g u (DeRham.dolClass P p 0 α))

theorem connection_closed (hg : g.Kahler) (α : cycles (P.dbar ⊤ p) 0) :
    u.metric.connection.D ⊤ (P.asMixed ⊤ p 0 α.val) = 0 := by
  have h := DeRham.representative_closed g u hg (DeRham.dolClass P p 0 α)
  rw [representative_eq] at h
  exact h

theorem partial_closed (hg : g.Kahler) (α : cycles (P.dbar ⊤ p) 0) :
    u.metric.partialH ⊤ p 0 α.val = 0 := by
  have h := ((pure_closed_iff u.metric (v := P.asMixed ⊤ p 0 α.val)
    α.val.property.2).mp (connection_closed g u hg α)).1
  rw [hol_typed] at h
  exact P.asMixed_injective ⊤ (p + 1) 0 (h.trans (map_zero _).symm)

/-- The usual scalar one-form, stated on the actual kernel of dbar. -/
theorem one_form (hg : g.Kahler) (α : cycles ((ProductBundle.bundle A 1).dbar ⊤ 1) 0) :
    (IsUnitaryFlat.trivial A 1).metric.connection.D ⊤
      ((ProductBundle.bundle A 1).asMixed ⊤ 1 0 α.val) = 0 ∧
    (IsUnitaryFlat.trivial A 1).metric.partialH ⊤ 1 0 α.val = 0 :=
  ⟨connection_closed g (IsUnitaryFlat.trivial A 1) hg α,
    partial_closed g (IsUnitaryFlat.trivial A 1) hg α⟩

end
end KT3.KahlerClosed

#print axioms KT3.KahlerClosed.representative_eq
#print axioms KT3.KahlerClosed.connection_closed
#print axioms KT3.KahlerClosed.partial_closed
#print axioms KT3.KahlerClosed.one_form