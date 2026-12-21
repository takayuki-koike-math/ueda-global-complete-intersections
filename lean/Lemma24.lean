import JetDiagonal
import JetVanishNormal

/-! # Lemma 2.4 on fixed hypersurface charts

Only the geometric infinite-type hypothesis and non-torsion are used.
There is no convergence, common domain, or simultaneous choice of jets
in the hypotheses. The degree m+1 correction occupies positive slot m. -/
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


theorem infinite_of_finite (hf : P.FiniteSystem f N) : P.InfiniteType N := by
  intro l hl
  have hu := P.root_system hf hl
  refine ⟨P.finiteRoot f l,?_,?_⟩
  · intro j p hj
    have ha := (P.finite_graph f hf.hol l hj).1
    exact ⟨ha.1,ha.2.1,P.finite_derivative f hf.hol l hj⟩
  · intro j k p hj hk
    exact ((hu.glue j k p hj hk).lower (P.jet_w hj) (Nat.le_succ (l+1))).big

structure FormalCorrection (N : Edges U Torus) (f : Site U → ℕ → ℂ) : Prop where
  slot : ∀ s, f s 0 = 0
  formal : P.Formal N f
  finite : P.FiniteSystem f N
  first : ∀ j, P.finiteRoot f 0 j = P.w j
  derivative : ∀ m j p, p ∈ U j →
    fderiv ℂ (P.finiteRoot f m j ∘ (P.c j).symm) (P.z j p) =
      fderiv ℂ (P.w j ∘ (P.c j).symm) (P.z j p)
  ideal : ∀ m j k p, p ∈ U j → p ∈ U k →
    IdealOrder i (i.val.base p) (m+2)
      (fun x => transition N j k p * P.finiteRoot f m k x - P.finiteRoot f m j x)
  neighborhood : ∀ m : ℕ, ∃ V : J → Opens X, (∀ j, V j ≤ P.W j) ∧
    (∀ j p, i.val.base p ∈ V j ↔ p ∈ U j) ∧
    ∀ j x, x ∈ V j →
      AX.Good (P.finiteRoot f m j) x ∧ AX.Good (P.finiteUnit f m j) x ∧
      P.finiteUnit f m j x ≠ 0 ∧
      P.w j x = P.finiteRoot f m j x + ∑ l ∈ Finset.Icc 1 m,
        P.correctionAt f j x l * P.finiteRoot f m j x ^ (l+1) ∧
      P.w j x = P.finiteUnit f m j x * P.finiteRoot f m j x ∧
      (P.finiteRoot f m j x = 0 ↔ P.w j x = 0) ∧
      (P.w j x = 0 → P.finiteUnit f m j x = 1)

theorem formal_correction [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (hn : P.Normalized N) (nt : NoTorsion cov N cl)
    (h : P.InfiniteType N) : ∃! f, P.FormalCorrection N f := by
  obtain ⟨f,⟨hz,hf⟩,hu⟩ := P.finite_exists_unique hn nt h
  have ha := P.finite_formal hn nt hf
  refine ⟨f,⟨hz,ha,hf,P.finiteRoot_zero f,fun m _ _ hj => P.finite_derivative f hf.hol m hj,
    fun m _ _ _ hj hk => P.formal_ideal h ha m hj hk,P.finite_neighborhood f hf.hol⟩,?_⟩
  exact fun g hg => hu g ⟨hg.slot,hg.finite⟩

open KT3.LaurentFamily

theorem lemma_2_4_hypersurface [CompactSpace X] [T2Space X] [ConnectedSpace Y]
    {q : ℕ} {bx : AX.Pure (q+1+1)}
    (P : ProductCover i U (q+1)) (by' : A.Pure (q+1)) (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)
    (nt : FlatPicard.Nontorsion (normalLine hi bx by')) (h : P.InfiniteIdealType N) :
    ∃! f, P.FormalCorrection N f := by
  let : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
    from hi.closed).compactSpace
  exact P.formal_correction (cl := cl) hn ((P.normal_nontorsion_iff by' hi cov N cl hn).mp nt)
    ((P.infinite_type_iff_ideal N).mpr h)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.infinite_of_finite
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.formal_correction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.lemma_2_4_hypersurface
