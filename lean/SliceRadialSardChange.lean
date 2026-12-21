import SliceAtlasSardBase

/-! # Prescribing one nonconstant output in the submersion coordinates

Choose a projection L onto one component with nonzero differential.
Complete its row in both source and target using ANNS III.2.7, and
apply the analytic local inverse theorem in the source.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI.Sard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {n m l b : ℕ}

variable {F : H n → H m} {x : H n}

theorem projection (D : H n →L[ℂ] H m) (hd : D ≠ 0) :
    ∃ L : H m →L[ℂ] H 1, Function.Surjective (L.comp D) := by
  have he : ∃ u a, D u a ≠ 0 := by
    by_contra! h
    apply hd
    exact ContinuousLinearMap.ext (fun u => funext (h u))
  obtain ⟨u,a,hu⟩ := he
  let L : H m →L[ℂ] H 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj a
  refine ⟨L,fun y => ⟨(y 0 / D u a) • u,?_⟩⟩
  funext i
  change D ((y 0 / D u a) • u) a = y i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hu,Subsingleton.elim i 0]

theorem prescribe (ha : AnalyticAt ℂ F x) (hd : fderiv ℂ F x ≠ 0) :
    ∃ l b, l < n ∧ ∃ (e : H m ≃L[ℂ] H b × H 1)
      (φ : H n → H l × H 1) (g : H l × H 1 → H n) (U : Set (H n)) (V : Set (H l × H 1)), x ∈ U ∧
        Biholomorphic φ g U V ∧ ∀ z, (e (F z)).2 = (φ z).2 := by
  obtain ⟨L,hL⟩ := projection _ hd
  have hl : Function.Surjective L := by
    intro y
    obtain ⟨u,hu⟩ := hL y
    exact ⟨_,hu⟩
  obtain ⟨l,hn,P,hP⟩ := Slice.complete_rows _ hL
  obtain ⟨b,_,R,hR⟩ := Slice.complete_rows L hl
  let e : H m ≃L[ℂ] H b × H 1 :=
    (LinearEquiv.ofBijective (R.prod L).toLinearMap hR).toContinuousLinearEquiv
  let φ := fun z => (P z,L (F z))
  have hp : AnalyticAt ℂ φ x := (P.analyticAt x).prod ((L.analyticAt _).comp ha)
  have he : Function.Bijective (fderiv ℂ φ x) := by
    have h := P.hasFDerivAt.prodMk (L.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt)
    rw [show fderiv ℂ φ x = _ from h.fderiv]
    exact hP
  obtain ⟨g,U,V,hx,_,_,_,hi⟩ := Biholomorphic.local_inverse hp he univ_mem univ_mem
  exact ⟨l,b,by omega,e,φ,g,U,V,hx,hi,fun _ => rfl⟩

theorem critical_comp {g : H l × H 1 → H n} (e : H m ≃L[ℂ] H b × H 1)
    {y : H l × H 1} (hg : AnalyticAt ℂ g y) (ha : AnalyticAt ℂ F (g y))
    (hc : ¬ Function.Surjective (fderiv ℂ F (g y))) :
    ¬ Function.Surjective (fderiv ℂ (fun z => e (F (g z))) y) := by
  have hd := e.hasFDerivAt.comp y
    (ha.differentiableAt.hasFDerivAt.comp y hg.differentiableAt.hasFDerivAt)
  intro h
  apply hc
  intro w
  obtain ⟨v,hv⟩ := h (e w)
  exact ⟨fderiv ℂ g y v,e.injective ((DFunLike.congr_fun hd.fderiv.symm v).trans hv)⟩

end KT3.CI.Sard
end

#print axioms KT3.CI.Sard.projection
#print axioms KT3.CI.Sard.prescribe
#print axioms KT3.CI.Sard.critical_comp
