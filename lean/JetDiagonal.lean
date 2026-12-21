import JetInduction
import JetRealize

/-! # The unique formal inverse on fixed product charts -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)


theorem formal_unique (h : P.InfiniteType N) (hf : P.Formal N f) (hg : P.Formal N g)
    (s : Site U) (l : ℕ) (hl : 0 < l) : f s l = g s l :=
  P.prefix_unique (m := l) (d := l) h
    ⟨hf.1,fun d _ => hf.2 d⟩ ⟨hg.1,fun d _ => hg.2 d⟩
    le_rfl le_rfl s l hl le_rfl

variable [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (nt : NoTorsion cov N cl) (h : P.InfiniteType N)


include hn nt h in
theorem formal_exists : ∃ f : Site U → ℕ → ℂ, (∀ s, f s 0 = 0) ∧ P.Formal N f := by
  choose b hb using P.through_all hn nt h
  let a (s : Site U) (l : ℕ) := if l = 0 then 0 else b l s l
  have ha (l : ℕ) (hl : 0 < l) (s : Site U) : a s l = b l s l := ite_eq_right hl.ne'
  refine ⟨a,fun _ => ite_eq_left rfl,?_,?_⟩
  · intro l hl
    rw [show (fun s => a s l) = fun s => b l s l from funext (ha l hl)]
    exact (hb l).hol l hl
  · intro m u hu
    refine P.approx_transfer (f := b m) ?_ ((hb m).fits _ le_rfl u hu)
    intro s l hl hlm
    exact (P.prefix_unique h (hb m) (hb l) hlm le_rfl s l hl le_rfl).trans (ha l hl s).symm

include hn nt h in
theorem finite_unique (hf : P.FiniteSystem f N) (hg : P.FiniteSystem g N)
    (s : Site U) (l : ℕ) (hl : 0 < l) : f s l = g s l :=
  P.formal_unique h (P.finite_formal hn nt hf) (P.finite_formal hn nt hg) s l hl

/- The unused slot is fixed to zero only to express literal uniqueness as a function. -/
include hn nt h in
theorem finite_exists_unique : ∃! f : Site U → ℕ → ℂ, (∀ s, f s 0 = 0) ∧ P.FiniteSystem f N := by
  obtain ⟨f,hz,hf⟩ := P.formal_exists hn nt h
  have hf' := P.formal_finite h hf
  refine ⟨f,⟨hz,hf'⟩,?_⟩
  rintro g ⟨hg,hs⟩
  funext s l
  cases l with
  | zero => exact (hg s).trans (hz s).symm
  | succ l => exact P.finite_unique hn nt h hs hf' s _ (Nat.succ_pos _)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.formal_unique
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.formal_exists
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_unique
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_exists_unique
