import LeadingClass
import PoleTrace
import OrthogonalLimit

/-!
# The actual pole and the orthogonal limit in (4.13)–(4.14)

The input along each overlap is the finite Laurent polynomial sampled
at points whose coordinate ratio tends to the normal transition.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.Leading
noncomputable section
variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
  {a N : Edges U Torus}


def HasValue (U : I → Opens Y) (f : I → Y → ℂ) :=
  ∃ j p, p ∈ U j ∧ f j p ≠ 0

/-- Each side samples the actual coefficients in its own chart. This rules
out spurious higher-order terms that merely tend to zero on the base. -/
def Samples {ν : ℕ} {c : ℕ → ℂ} {t : ℂ} {z : ℕ → ℂ}
    (T : Trace ν c t z) (f : ℕ → I → Y → ℂ) (j : I) : Prop :=
  ∀ᶠ n in atTop, ∃ p ∈ U j, ∀ l ≤ ν, T.c l n = f l j p

structure LaurentData (A : ComplexGeometry.Atlas Y) (a N : Edges U Torus) (ν : ℕ) where
  f : ℕ → I → Y → ℂ
  hol : ∀ l ≤ ν, Hol A U (f l)
  normalized : HasValue U (f 0)
  overlap : ∀ j k p, p ∈ U j → p ∈ U k → ∃ z : ℕ → ℂ,
    ∃ L : Trace ν (fun l => f l j p) 1 z,
    ∃ R : Trace ν (fun l => f l k p) (transition N j k p) z,
    Tendsto z atTop (𝓝 0) ∧ Samples (U := U) L f j ∧ Samples (U := U) R f k ∧
    Tendsto (fun n => transition a j k p * eval ν R.c R.w n - eval ν L.c L.w n)
      atTop (𝓝 0)

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (A : ComplexGeometry.Atlas Y)
  (hu : iSup U = ⊤) (ha : Cech.Closed a) (hN : Cech.Closed N)

theorem actual_pole {ν : ℕ} (D : LaurentData A a N ν)
    (hne : Cech.classOf hu a ha ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ ν ∧ HasValue U (D.f m) ∧
      (∀ l, m < l → l ≤ ν → ¬HasValue U (D.f l)) ∧
      Cech.classOf hu a ha = -(m • Cech.classOf hu N hN) := by
  classical
  let S := (Finset.range (ν+1)).filter fun l => HasValue U (D.f l)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos ν),D.normalized⟩⟩
  let m := S.max' hs
  have hm : m ∈ S := S.max'_mem hs
  obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hm
  have hle : m ≤ ν := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have higher (l : ℕ) (hl : m < l) (hl' : l ≤ ν) : ¬HasValue U (D.f l) := by
    intro h
    exact (not_le.mpr hl) (S.le_max' l (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl'),h⟩))
  have eq : Cech.classOf hu a ha = -(m • Cech.classOf hu N hN) := by
    apply leading_class A hu ha hN (D.hol m hle) _ hv
    intro j k p hj hk
    obtain ⟨z,L,R,hz,sl,sr,hg⟩ := D.overlap j k p hj hk
    apply compare L R hz hle _ _ hg
    · intro l hl hl'
      filter_upwards [sl] with n hn
      obtain ⟨q,hq,he⟩ := hn
      rw [he l hl']
      exact not_ne_iff.mp fun hnz => higher l hl hl' ⟨j,q,hq,hnz⟩
    · intro l hl hl'
      filter_upwards [sr] with n hn
      obtain ⟨q,hq,he⟩ := hn
      rw [he l hl']
      exact not_ne_iff.mp fun hnz => higher l hl hl' ⟨k,q,hq,hnz⟩
  refine ⟨m,Nat.pos_of_ne_zero ?_,hle,hv,higher,eq⟩
  intro he
  apply hne
  simpa only [he,zero_smul,neg_zero] using eq

variable {G : Type} [AddCommGroup G] (restrict : G →+ Cech.Class Y Torus)
  (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf hu N hN)

include noExt in
theorem negative_no_sections {m : ℕ} (hm : 0 < m) {f : I → Y → ℂ}
    (hf : Hol A U f)
    (glue : ∀ j k p, p ∈ U j → p ∈ U k →
      (transition N j k p)⁻¹ ^ m * f k p = f j p) :
    ∀ j p, p ∈ U j → f j p = 0 := by
  intro j p hp
  by_contra hx
  have hz := class_zero_of_section A hu (closed_power hN (-(m : ℤ))) hf (by
    intro i k q hi hk
    rw [transition_power,zpow_neg,zpow_natCast,← inv_pow]
    exact glue i k q hi hk) ⟨j,p,hp,hx⟩
  rw [class_power hu hN,neg_smul,natCast_zsmul,neg_eq_zero] at hz
  exact noExt m hm 0 ((map_zero restrict).trans hz.symm)

include noExt in
theorem general_direction {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (gauge : H → Cech.Class Y Torus)
    (extend : ∀ v ∈ V, ∃ g, restrict g = gauge v)
    {η : ℕ → H} (ht : Tendsto η atTop (𝓝 0))
    (data : ∀ n, ∃ (e : Edges U Torus) (he : Cech.Closed e) (ν : ℕ),
      Nonempty (LaurentData A e N ν) ∧ Cech.classOf hu e he ≠ 0 ∧
      gauge (η n) = Cech.classOf hu e he) :
    Nonempty (KT3.OrthogonalLimit V η) := by
  apply KT3.orthogonal_limit V ht
  intro n hn
  obtain ⟨g,hg⟩ := extend _ hn
  obtain ⟨e,he,ν,⟨D⟩,hne,hη⟩ := data n
  obtain ⟨m,hm,_,_,_,eq⟩ := actual_pole A hu he hN D hne
  apply noExt m hm (-g)
  rw [map_neg,hg,hη,eq,neg_neg]

end
end KT3.Leading

#print axioms KT3.Leading.actual_pole
#print axioms KT3.Leading.negative_no_sections
#print axioms KT3.Leading.general_direction
