import PotentialTurns

/-! # A single choice of local potentials on a real basis suffices -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily
open HodgeGauge
noncomputable section

variable {Y : TopCat.{0}} {J H ι : Type} {O : J → Opens Y}

structure LinearPotentials (O : J → Opens Y) (H : Type) [AddCommGroup H] [Module ℝ H] where
  p : J → Y → H →ₗ[ℝ] ℝ
  loc : ∀ η i j, IsLocallyConstant
    (fun y : ↥((O i : Set Y) ∩ O j) => p j y.val η - p i y.val η)

namespace LinearPotentials

section Linear
variable [AddCommGroup H] [Module ℝ H] (D : LinearPotentials O H)
  (B : Module.Basis ι ℝ H) (d : ι → Potential O)

def atForm (η : H) : Potential O := ⟨fun j x => D.p j x η, D.loc η⟩

def ofBasis : LinearPotentials O H where
  p j x := B.constr ℝ (fun i => (d i).p j x)
  loc η j k := by
    let U := ↥((O j : Set Y) ∩ O k)
    let f : ι → LocallyConstant U ℝ := fun i => ⟨_, (d i).loc j k⟩
    let g := B.constr ℝ f
    have e (x : U) :
        B.constr ℝ (fun i => (d i).p k x.val) - B.constr ℝ (fun i => (d i).p j x.val) =
          (show LocallyConstant U ℝ →ₗ[ℝ] ℝ from ⟨⟨fun a => a x,fun _ _ => rfl⟩,
            fun _ _ => rfl⟩).comp g := by
      apply B.ext
      intro i
      rw [LinearMap.sub_apply,LinearMap.comp_apply]
      simp only [g,Module.Basis.constr_basis]
      rfl
    convert (g η).isLocallyConstant using 1
    funext x
    exact DFunLike.congr_fun (e x) η

theorem at_basis (i : ι) : (ofBasis B d).atForm (B i) = d i := by
  have e : ((ofBasis B d).atForm (B i)).p = (d i).p := by
    funext j x
    exact Module.Basis.constr_basis B ℝ (fun l => (d l).p j x) i
  generalize (ofBasis B d).atForm (B i) = a at *
  generalize d i = b at *
  cases a
  cases b
  congr

def toClass (hu : iSup O = ⊤) : H →ₗ[ℝ] Cech.Class Y ℝ where
  toFun η := classOf hu (D.atForm η).edge (D.atForm η).closed
  map_add' x y := by
    have h : (D.atForm (x+y)).edge = (D.atForm x).edge + (D.atForm y).edge := by
      funext t
      apply Subtype.ext
      funext a
      change D.p (t 1) a.val (x+y) - D.p (t 0) a.val (x+y) =
        (D.p (t 1) a.val x - D.p (t 0) a.val x) + (D.p (t 1) a.val y - D.p (t 0) a.val y)
      rw [map_add,map_add]
      abel
    simp only [h]
    exact add_class hu _ _ (D.atForm x).closed (D.atForm y).closed
  map_smul' r x := by
    have h : (D.atForm (r • x)).edge = cm O (change Y (scale r)) 1 (D.atForm x).edge := by
      funext t
      apply Subtype.ext
      funext a
      change D.p (t 1) a.val (r • x) - D.p (t 0) a.val (r • x) =
        r * (D.p (t 1) a.val x - D.p (t 0) a.val x)
      rw [map_smul,map_smul,mul_sub]
      rfl
    simp only [h]
    exact (class_smul hu _ (D.atForm x).closed r).symm

end Linear

section Limits

variable [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (D : LinearPotentials O H) {η : ℕ → H}

theorem tendsto_real (hη : Tendsto η atTop (𝓝 0)) (j : J) (x : Y) :
    Tendsto (fun n => (D.atForm (η n)).p j x) atTop (𝓝 0) := by
  have h := ((D.p j x).continuous_of_finiteDimensional.tendsto 0).comp hη
  rw [map_zero] at h
  exact h

theorem tendsto (hη : Tendsto η atTop (𝓝 0)) (j : J) (x : Y) :
    Tendsto (fun n => HodgeGauge.factor * ((D.atForm (η n)).p j x : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (D.tendsto_real hη j x)
  simpa only [Complex.ofReal_zero,mul_zero,Function.comp_apply] using
    h.const_mul HodgeGauge.factor


end Limits

section Comparison
variable {B P R : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Submodule ℂ H} (eY : Cech.Class Y ℝ ≃ₗ[ℝ] R)
  (r : HodgeRestriction B H P R V) (hu : iSup O = ⊤)
  (b : Module.Basis ι ℝ H) (d : ι → Potential O)

/-- It suffices to compare the Čech and Hodge classes on the chosen basis. -/
theorem compare_basis
    (h : ∀ i, HodgeGauge.factor • eY (classOf hu (d i).edge (d i).closed) = -r.hodgeY (b i))
    (η : H) : HodgeGauge.factor • eY ((ofBasis b d).toClass hu η) = -r.hodgeY η := by
  have eq : (form eY r).comp ((ofBasis b d).toClass hu) = -LinearMap.id := by
    apply b.ext
    intro i
    apply r.hodgeY.injective
    rw [LinearMap.comp_apply,form_hodge,LinearMap.neg_apply,LinearMap.id_apply,map_neg]
    change HodgeGauge.factor • eY (classOf hu ((ofBasis b d).atForm (b i)).edge
      ((ofBasis b d).atForm (b i)).closed) = _
    rw [at_basis]
    exact h i
  rw [← form_hodge eY r]
  change r.hodgeY (((form eY r).comp ((ofBasis b d).toClass hu)) η) = _
  rw [eq,LinearMap.neg_apply,LinearMap.id_apply,map_neg]

end Comparison

end LinearPotentials
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.LinearPotentials.compare_basis
#print axioms KT3.LaurentFamily.LinearPotentials.tendsto_real
#print axioms KT3.LaurentFamily.LinearPotentials.ofBasis
#print axioms KT3.LaurentFamily.LinearPotentials.toClass
#print axioms KT3.LaurentFamily.LinearPotentials.tendsto
