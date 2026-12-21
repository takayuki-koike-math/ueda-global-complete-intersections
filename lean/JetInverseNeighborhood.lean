import JetInverse

/-! # The finite inverses define the same local ideals on an open neighborhood -/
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

def finiteUnit (j : J) (x : X) :=
  1 + ∑ l ∈ Finset.Icc 1 m, P.correctionAt f j x l * P.finiteRoot f m j x ^ l

theorem finiteUnit_one {x : X} (h : P.finiteRoot f m j x = 0) :
    P.finiteUnit f m j x = 1 := by
  unfold finiteUnit
  rw [Finset.sum_eq_zero,add_zero]
  intro l hl
  rw [h,zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1),mul_zero]

theorem finiteUnit_mul (j : J) (x : X) :
    P.finiteUnit f m j x * P.finiteRoot f m j x =
      P.finiteRoot f m j x + ∑ l ∈ Finset.Icc 1 m,
        P.correctionAt f j x l * P.finiteRoot f m j x ^ (l+1) := by
  simp only [finiteUnit,add_mul,one_mul,Finset.sum_mul,pow_succ,mul_assoc]

include hf in
theorem finiteUnit_good (hj : p ∈ U j) : AX.Good (P.finiteUnit f m j) (i.val.base p) := by
  have hx := (P.trace j p).mpr hj
  have h := (P.finite_graph f hf m hj).1.1
  let c := (AX.chart (i.val.base p)).e
  let z := c (i.val.base p)
  have hu : AnalyticAt ℂ (P.finiteRoot f m j ∘ c.symm) z := h
  have ha (l : ℕ) (hl : l ∈ Finset.Icc 1 m) :
      AnalyticAt ℂ (fun t => P.correctionAt f j (c.symm t) l) z :=
    (hf l (Finset.mem_Icc.mp hl).1 j _ (P.project hx).1).comp (P.regular hx)
  change AnalyticAt ℂ (fun t => 1 + ∑ l ∈ Finset.Icc 1 m,
    P.correctionAt f j (c.symm t) l * P.finiteRoot f m j (c.symm t) ^ l) z
  exact analyticAt_const.add (Finset.analyticAt_fun_sum (Finset.Icc 1 m)
    (f := fun l t => P.correctionAt f j (c.symm t) l * P.finiteRoot f m j (c.symm t) ^ l)
    fun l hl => (ha l hl).mul (hu.pow l))

include hf in
/-- The neighborhood depends on the truncation order and contains the
entire base patch. The factor relating the two generators equals one along
the zero section, so the first-order frame is unchanged. -/
theorem finite_neighborhood :
    ∃ V : J → Opens X, (∀ j, V j ≤ P.W j) ∧
      (∀ j p, i.val.base p ∈ V j ↔ p ∈ U j) ∧
      ∀ j x, x ∈ V j →
        AX.Good (P.finiteRoot f m j) x ∧ AX.Good (P.finiteUnit f m j) x ∧
        P.finiteUnit f m j x ≠ 0 ∧
        P.w j x = P.finiteRoot f m j x + ∑ l ∈ Finset.Icc 1 m,
          P.correctionAt f j x l * P.finiteRoot f m j x ^ (l+1) ∧
        P.w j x = P.finiteUnit f m j x * P.finiteRoot f m j x ∧
        (P.finiteRoot f m j x = 0 ↔ P.w j x = 0) ∧
        (P.w j x = 0 → P.finiteUnit f m j x = 1) := by
  let D (j : J) := {x : X | x ∈ P.W j ∧ AX.Good (P.finiteRoot f m j) x ∧
    AX.Good (P.finiteUnit f m j) x ∧ P.finiteUnit f m j x ≠ 0 ∧
    P.w j x = P.finiteRoot f m j x + ∑ l ∈ Finset.Icc 1 m,
      P.correctionAt f j x l * P.finiteRoot f m j x ^ (l+1)}
  let V (j : J) : Opens X := ⟨interior (D j),isOpen_interior⟩
  have sub (j : J) : V j ≤ P.W j := fun _ hx => (show _ ∈ D j from interior_subset hx).1
  refine ⟨V,sub,?_,?_⟩
  · intro j p
    refine ⟨fun hx => (P.trace j p).mp (sub j hx),fun hj => ?_⟩
    have h := (P.finite_graph f hf m hj).1
    have a := P.finiteUnit_good f hf m hj
    have hn := (P.finiteUnit_one f m h.2.1).trans_ne one_ne_zero
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj),h.1.near,a.near,
      a.continuousAt.eventually_ne hn,h.2.2] with x hx hu ha hv he
    exact ⟨hx,hu,ha,hv,he⟩
  · intro j x hx
    obtain ⟨_,hu,ha,hv,he⟩ := (show x ∈ D j from interior_subset hx)
    have hm := he.trans (P.finiteUnit_mul f m j x).symm
    have hz : P.finiteRoot f m j x = 0 ↔ P.w j x = 0 := by
      rw [hm,mul_eq_zero,or_iff_right hv]
    exact ⟨hu,ha,hv,he,hm,hz,fun h => P.finiteUnit_one f m (hz.mpr h)⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover

#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finiteUnit_one
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finiteUnit_mul
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finiteUnit_good
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_neighborhood
