import JetInverseNeighborhood

/-! # The first derivatives and overlap errors of the selected finite inverses -/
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

theorem finiteRoot_zero (j : J) : P.finiteRoot f 0 j = P.w j := by
  funext x
  symm
  unfold finiteRoot JetInverse.root
  apply eq_selectedRoot
  · simp
  · intro v hv _
    simpa using hv.symm

include hf in
theorem finite_derivative (hj : p ∈ U j) :
    fderiv ℂ (P.finiteRoot f m j ∘ (P.c j).symm) (P.z j p) =
      fderiv ℂ (P.w j ∘ (P.c j).symm) (P.z j p) := by
  let c := P.c j
  let u := P.finiteRoot f m j ∘ c.symm
  let b := P.finiteUnit f m j ∘ c.symm
  let z := P.z j p
  have hx := P.inside hj
  have hu := (P.finite_graph f hf m hj).1
  have ha : AnalyticAt ℂ u z := (Atlas.good_iff (P.ambient j) hx).mp hu.1
  have hb : AnalyticAt ℂ b z :=
    (Atlas.good_iff (P.ambient j) hx).mp (P.finiteUnit_good f hf m hj)
  have hu₀ : u z = 0 := by
    change P.finiteRoot f m j ((P.c j).symm (P.c j (i.val.base p))) = 0
    rw [(P.c j).left_inv hx,hu.2.1]
  have hb₀ : b z = 1 := by
    change P.finiteUnit f m j ((P.c j).symm (P.c j (i.val.base p))) = 1
    rw [(P.c j).left_inv hx]
    exact P.finiteUnit_one f m hu.2.1
  have he : P.w j ∘ c.symm =ᶠ[𝓝 z] b * u := by
    filter_upwards [(c.tendsto_symm hx).eventually hu.2.2] with t ht
    exact ht.trans (P.finiteUnit_mul f m j (c.symm t)).symm
  change fderiv ℂ u z = fderiv ℂ (P.w j ∘ c.symm) z
  rw [he.fderiv_eq,(hb.differentiableAt.hasFDerivAt.mul ha.differentiableAt.hasFDerivAt).fderiv]
  ext v
  simp [hu₀,hb₀]

theorem finiteRoot_stage {N : Edges U Torus} (h : P.FiniteSystem f N) (hm : 0 < m)
    {k : J} (hj : p ∈ U j) (hk : p ∈ U k) :
    (fun x => transition N j k p * P.finiteRoot f m k x - P.finiteRoot f m j x)
      =O[𝓝 (show X from i.val.base p)] (fun x => P.w j x ^ (m+2)) := by
  obtain ⟨u,hu,ho⟩ := h.stage m hm
  refine (ho j k p hj hk).congr' ?_ EventuallyEq.rfl
  filter_upwards [(P.finite_graph f h.hol m hj).2 _ (hu j p hj),
    (P.finite_graph f h.hol m hk).2 _ (hu k p hk)] with x hj' hk'
  rw [hj',hk']

end
end KT3.SerreRestriction.StepTwo.ProductCover

#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finiteRoot_zero
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_derivative
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finiteRoot_stage
