import CorrectionStages
import JetInverseLocal

/-! # Analytic inverses of the truncated coordinate changes on each patch -/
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
    {j : J} {p : Y}

variable (f : Site U → ℕ → ℂ)

variable (hf : ∀ l, 0 < l → Hol A U (readBase (fun s => f s l))) (m : ℕ)

/-- One pointwise choice of polynomial root per patch and order. -/
def finiteRoot (j : J) :=
  JetInverse.root (P.w j) (fun l x => P.correctionAt f j x l) m

include hf in
theorem finite_graph (hj : p ∈ U j) :
    P.InverseAt f m j p (P.finiteRoot f m j) ∧
    ∀ u : X → ℂ, P.InverseAt f m j p u →
      P.finiteRoot f m j =ᶠ[𝓝 (show X from i.val.base p)] u := by
  let a (l : ℕ) (x : X) := P.correctionAt f j x l
  have hx := (P.trace j p).mpr hj
  have hw : AX.Good (P.w j) (i.val.base p) := Atlas.extend_good (eqn (P.frame j)) hx
  have hw₀ : P.w j (i.val.base p) = 0 := IdealSequence.zero p hx (P.frame j)
  have ha (l : ℕ) (hl : l ∈ Finset.Icc 1 m) : AX.Good (a l) (i.val.base p) :=
    (hf l (Finset.mem_Icc.mp hl).1 j _ (P.project hx).1).comp (P.regular hx)
  obtain ⟨h,h0,_⟩ := JetInverse.on_atlas hw hw₀ ha
  refine ⟨⟨h,h0,?_⟩,?_⟩
  · exact (JetInverse.on_graph hw hw₀ ha h h0).mono fun _ he => (he.mpr rfl).symm
  · intro u hu
    filter_upwards [JetInverse.on_graph hw hw₀ ha hu.1 hu.2.1,hu.2.2] with x hr he
    exact hr.mp he.symm

include hf in
theorem finite_inverse :
    ∃ u : J → X → ℂ, ∀ j p, p ∈ U j → P.InverseAt f m j p (u j) :=
  ⟨P.finiteRoot f m,fun _ _ hj => (P.finite_graph f hf m hj).1⟩

include hf in
theorem finite_inverse_unique (hj : p ∈ U j) {u v : X → ℂ}
    (hu : P.InverseAt f m j p u) (hv : P.InverseAt f m j p v) :
    u =ᶠ[𝓝 (show X from i.val.base p)] v := by
  have h := (P.finite_graph f hf m hj).2
  exact (h _ hu).symm.trans (h _ hv)

end
end KT3.SerreRestriction.StepTwo.ProductCover

#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_graph
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_inverse
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_inverse_unique
