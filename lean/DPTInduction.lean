import DPTStart
import DPTChainStep

/-! # §2.2. Passing the degree-one condition to successive fundamental equations -/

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

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down.Bertini KT3.CI.DP.Hilbert.Graded


variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- Each regular equation lowers the order of the Hilbert difference
and the required length of the auxiliary sequence by one. We isolate
the criterion for regularity at degree one as the input H. -/
theorem all_cuts_of_unit {r : ℕ} (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)
    (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (H : ∀ {J : Levels T.X} {d : ℕ} {p : T.X → ℂ},
      IdealOn (system T) J → p ∈ (system T).R 1 → p ∉ J 1 →
      (∀ᶠ k in atTop, delta 1 d (qdim (system T) J) k = 1) →
      (∀ᶠ l in atTop, Chain (system T) l (d+1) J) →
      Regular (system T) J 1 p)
    (j : Fin (r+2)) :
    ∀ k, ∀ u : Rk T k, times (s j) k u ∈ part s j.val (k+1) → u ∈ part s j.val k := by
  have step (a d : ℕ) (had : a+d = r+2) :
      IdealOn (system T) («prefix» s a) ∧
      (∀ᶠ k in atTop, delta 1 d (qdim (system T) («prefix» s a)) k = 1) ∧
      (∀ᶠ l in atTop, Chain (system T) l (d+1) («prefix» s a)) := by
    induction a generalizing d with
    | zero =>
      rw [Nat.zero_add] at had
      rw [prefix_zero,had]
      exact ⟨empty_ideal _,start_degree b hm hp he hd,start_chain b hm hp he⟩
    | succ a ih =>
      let t : Fin (r+2) := ⟨a,by omega⟩
      obtain ⟨hJ,hδ,hC⟩ := ih (d+1) (by omega)
      have ht : coordSec (s t) ∈ (system T).R 1 := coordSec_mem _
      have hr := H hJ ht (prefix_nonzero s hc t) hδ hC
      rw [show a+1 = t.val+1 from rfl,prefix_step]
      refine ⟨hJ.cut ht,pass_delta hJ ht hr hδ,?_⟩
      filter_upwards [hC,eventually_ge_atTop 1] with l hl hl'
      exact lose_one hJ hl' ht (d+1) hr hl
  obtain ⟨hJ,hδ,hC⟩ := step j.val (r+2-j.val) (by omega)
  exact prefix_regular s j (H hJ (coordSec_mem _) (prefix_nonzero s hc j) hδ hC)

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.all_cuts_of_unit
