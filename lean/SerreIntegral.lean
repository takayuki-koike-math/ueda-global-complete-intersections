import CanonicalDual
import StructureDual

/-! # The normalized residue in the ANNS integral convention. -/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Serre ANNS.NonnegativeCohomology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000

namespace KT3.StructureDual
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {q : ℕ} {b : A.Pure (q+1)}
    (g : Fundamental.Metric b)

abbrev Anti (A : Atlas X) := cycles ((line A).data.dbar ⊤ 0) 1

def antiClass (b : A.Pure (q+1)) (u : Anti A) : H1 A :=
  compare A (ordinary b (iso A) 1 (classOf _ (fun _ z => (line A).data.dbar_square z) 1 u))

theorem anti_surjective (b : A.Pure (q+1)) : Function.Surjective (antiClass b) :=
  (compare A).surjective.comp ((ordinary b (iso A) 1).surjective.comp
    (boundaries ((line A).data.dbar ⊤ 0) (fun _ z => (line A).data.dbar_square z) 1).mkQ_surjective)

theorem integral_pairing (u : Anti A) (θ : CanonicalDual.Cocycles (line A) (q+1) q) :
    Serre.integral (E := line A) g u.val θ.val =
    pairing g (Nat.add_comm 1 q) (CanonicalDual.project (iso A) b q θ) (antiClass b u) := by
  rw [CanonicalDual.integral_eq (iso A) g (Nat.add_comm 1 q) u θ _ rfl]
  let κ := ordinary b (iso A) 1 (classOf _ (fun _ z => (line A).data.dbar_square z) 1 u)
  change _ = induced (iso A) g (Nat.add_comm 1 q) ((compare A).symm (compare A κ)) _
  rw [LinearEquiv.symm_apply_apply]

/-- Whenever the cohomological residue has pairing one, all pairs of
representatives give integral one. The representatives exist as well. -/
theorem normalized {η : H1 A} {k : Group A (canonical b) q}
    (h : pairing g (Nat.add_comm 1 q) k η = 1) :
    (∃ u, antiClass b u = η) ∧ (∃ θ, CanonicalDual.project (iso A) b q θ = k) ∧
    ∀ u θ, antiClass b u = η → CanonicalDual.project (iso A) b q θ = k →
      Serre.integral (E := line A) g u.val θ.val = 1 := by
  refine ⟨anti_surjective b η,CanonicalDual.onto (iso A) b q k,?_⟩
  intro u θ hu hθ
  rw [integral_pairing g u θ,hθ,hu,h]

end
end KT3.StructureDual
#print axioms KT3.StructureDual.anti_surjective
#print axioms KT3.StructureDual.integral_pairing
#print axioms KT3.StructureDual.normalized
