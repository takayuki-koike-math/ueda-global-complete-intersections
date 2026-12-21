import SliceAtlasSardTopology

/-! # Critical strata with zero differential

A compact critical set with large local images cannot lie in a smooth
hypersurface even locally, by induction on the source dimension.
Thus if an analytic map vanishes there, its derivative also vanishes
there. Iteration applied to the first derivative of the original map
makes every positive-degree Taylor coefficient vanish on the diagonal.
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

variable {n m : ℕ} {F : H n → H m} {K : Set (H n)}

variable (ih : ∀ a < n, ∀ b, Thin a b) (hk : IsCompact K)
    (ha : AnalyticOnNhd ℂ F K) (hc : ∀ x ∈ K, ¬ Function.Surjective (fderiv ℂ F x))
    (hl : Large F K)

include ih hk ha hc hl
theorem no_slice {x : H n} (hx : x ∈ K) {w : H n → H 1}
    (hw : AnalyticAt ℂ w x) (hz : ∀ y ∈ K, w y = 0)
    (hs : Function.Surjective (fderiv ℂ w x)) : False := by
  obtain ⟨l,hn,e,he,_,_,_,hinv,heq⟩ := Slice.submersion_form hw hs (hz x hx) univ_mem
  obtain ⟨T,ht,hcl,hsu⟩ := exists_mem_nhds_isClosed_subset (e.open_source.mem_nhds he)
  let φ := Slice.first l 1 ∘ e
  let ψ := e.symm ∘ Slice.incl l 1
  let J := φ '' (K ∩ T)
  have hj : IsCompact J := (hk.inter_right hcl).image_of_continuousOn
    ((Slice.first l 1).continuous.comp_continuousOn
      (e.continuousOn.mono (inter_subset_right.trans hsu)))
  have key (y : H n) (hy : y ∈ K ∩ T) :
      ψ (φ y) = y ∧ AnalyticAt ℂ ψ (φ y) := by
    have he' : Slice.incl l 1 (φ y) = e y := Slice.incl_first ((heq y).trans (hz y hy.1))
    have ht' : Slice.incl l 1 (φ y) ∈ e.target := by rw [he']; exact e.map_source (hsu hy.2)
    refine ⟨?_,(hinv _ ht').comp ((Slice.incl l 1).analyticAt _)⟩
    exact (congrArg e.symm he').trans (e.left_inv (hsu hy.2))
  have hj' (z : H l) (hz : z ∈ J) : ψ z ∈ K ∧ AnalyticAt ℂ ψ z := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨by rw [(key y hy).1]; exact hy.1,(key y hy).2⟩
  have hg : AnalyticOnNhd ℂ (F ∘ ψ) J := fun z h =>
    (ha _ (hj' z h).1).comp (hj' z h).2
  have hcrit (z : H l) (h : z ∈ J) : ¬ Function.Surjective (fderiv ℂ (F ∘ ψ) z) := by
    obtain ⟨h₁,h₂⟩ := hj' z h
    rw [fderiv_comp _ (ha _ h₁).differentiableAt h₂.differentiableAt]
    intro hsur
    exact hc _ h₁ (fun t => by
      obtain ⟨u,hu⟩ := hsur t
      exact ⟨fderiv ℂ ψ z u,hu⟩)
  apply hl x hx T ht
  apply subset_empty_iff.mp
  rw [← ih l (by omega) m (F ∘ ψ) J hj hg hcrit]
  apply interior_mono
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨φ y,mem_image_of_mem φ hy,congrArg F (key y hy).1⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : H n → E}

theorem annihilator (hg : AnalyticOnNhd ℂ g K) (hz : ∀ y ∈ K, g y = 0)
    (x : H n) (hx : x ∈ K) : fderiv ℂ g x = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℂ g x u = 0
  by_contra h
  obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℂ) h
  let e : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let P := e.symm.toContinuousLinearMap.comp L
  apply no_slice ih hk ha hc hl hx ((P.analyticAt _).comp (hg x hx))
  · intro y hy
    rw [Function.comp_apply,hz _ hy,map_zero]
  · rw [fderiv_comp _ P.differentiableAt (hg x hx).differentiableAt,P.fderiv]
    intro y
    refine ⟨e y • u,?_⟩
    change e.symm (L (fderiv ℂ g x (e y • u))) = y
    rw [map_smul,map_smul,hL,smul_eq_mul,mul_one,e.symm_apply_apply]

variable [CompleteSpace E]

theorem diagonal_zero {x : H n} (hx : x ∈ K) (k : ℕ)
    (hg : AnalyticOnNhd ℂ g K) (hz : ∀ y ∈ K, g y = 0)
    {p : FormalMultilinearSeries ℂ (H n) E} {ρ : ENNReal}
    (hp : HasFPowerSeriesOnBall g p x ρ) (u : H n) :
    p k (fun _ => u) = 0 := by
  induction k generalizing E with
  | zero => exact (hp.coeff_zero _).trans (hz x hx)
  | succ k step =>
    have hg' : AnalyticOnNhd ℂ (fderiv ℂ g) K := fun y hy => (hg y hy).fderiv
    have hz' := annihilator ih hk ha hc hl hg hz
    have ht := DFunLike.congr_fun (step hg' hz' hp.fderiv) u
    rw [p.derivSeries_apply_diag,← Nat.cast_smul_eq_nsmul ℂ] at ht
    exact (smul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

theorem locally_constant {x : H n} (hx : x ∈ K)
    (hz : ∀ y ∈ K, fderiv ℂ F y = 0) : ∀ᶠ y in 𝓝 x, F y = F x := by
  obtain ⟨p,ρ,hp⟩ := ha x hx
  have hg' : AnalyticOnNhd ℂ (fderiv ℂ F) K := fun y hy => (ha y hy).fderiv
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  apply (hp.hasSum_sub hy).unique
  have h : (fun k => p k (fun _ => y - x)) = fun k => if k = 0 then F x else 0 := by
    funext k
    cases k with
    | zero => exact hp.coeff_zero _
    | succ k =>
      have ht := DFunLike.congr_fun
        (diagonal_zero ih hk ha hc hl hx k hg' hz hp.fderiv (y-x)) (y-x)
      rw [p.derivSeries_apply_diag] at ht
      exact (smul_eq_zero.mp ht).resolve_left (Nat.succ_ne_zero k)
  rw [h]
  exact hasSum_ite_eq 0 (F x)

theorem zero (hne : K.Nonempty) (hz : ∀ y ∈ K, fderiv ℂ F y = 0) : False := by
  obtain ⟨x,hx⟩ := hne
  have : Nontrivial (H m) := by
    by_contra! he
    exact hc x hx (fun z => ⟨0,Subsingleton.elim _ _⟩)
  apply hl x hx {y | F y = F x} (locally_constant ih hk ha hc hl hx hz)
  apply subset_empty_iff.mp
  rw [← interior_singleton (F x)]
  apply interior_mono
  rintro _ ⟨y,hy,rfl⟩
  exact hy.2

end KT3.CI.Sard
end
#print axioms KT3.CI.Sard.no_slice
#print axioms KT3.CI.Sard.annihilator
#print axioms KT3.CI.Sard.diagonal_zero
#print axioms KT3.CI.Sard.locally_constant
#print axioms KT3.CI.Sard.zero
