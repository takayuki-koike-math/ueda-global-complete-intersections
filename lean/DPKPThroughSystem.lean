import DPKPJet
import DPKPHighBertini
import DPKPMember

/-! # §2.1. The linear system of high sections through a fixed point -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent Down.Bertini

variable {T : Stage} {p : T.X} {i : T.L.data.I}

theorem through_value (t : sec T.L.sheaf ⊤) (hp : p ∈ T.L.data.U i) :
    components (fun _ : Fin 1 => t) (Strict.sheafFrame T.L i) p 0 =
      evalFrame T.L (T.L.data.localFrame i) p (T.L.data.fromSheaf ⊤ t) := by
  let z : T.L.data.U i := ⟨p,hp⟩
  rw [eval_section, ← KodairaEmbedding.value_eq T.L _ hp]
  exact components_val (fun _ : Fin 1 => t) (Strict.sheafFrame T.L i) le_rfl z 0

/-- Choose a section through the prescribed point with directional derivative one. -/
theorem through_jet {n : ℕ} (b : T.A.Pure (n+2)) (h : Interpolates T.L) (hp : p ∈ T.L.data.U i) :
    ∃ t : sec T.L.sheaf ⊤,
      evalFrame T.L (T.L.data.localFrame i) p (T.L.data.fromSheaf ⊤ t) = 0 ∧
      RegularAt b (fun _ : Fin 1 => t) p := by
  let e := T.L.data.localFrame i
  let a := Strict.sheafFrame T.L i
  let v : H (n+2) := 1
  obtain ⟨u,hu⟩ := jetMap_onto (n := n) b T.L e hp v h one_ne_zero (0,1)
  obtain ⟨t,rfl⟩ := (T.L.data.fromSheaf ⊤).surjective u
  refine ⟨t,congrArg Prod.fst hu,_,a,hp,fun _ => ?_⟩
  let c := b.coord p
  let F := components (fun _ : Fin 1 => t) a ∘ c.symm
  let P : H 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hf : AnalyticAt ℂ F (c p) := (Atlas.good_iff (b.admitted p) (b.mem p)).mp
    (components_good (fun _ : Fin 1 => t) a hp)
  have he : (fun y => evalFrame T.L e y (T.L.data.fromSheaf ⊤ t)) ∘ c.symm =ᶠ[𝓝 (c p)]
      P ∘ F := by
    filter_upwards [(c.tendsto_symm (b.mem p)).eventually
      ((T.L.data.U i).isOpen.eventually_mem hp)] with z hz
    exact (through_value t hz).symm
  have hd : fderiv ℂ ((fun y => evalFrame T.L e y (T.L.data.fromSheaf ⊤ t)) ∘ c.symm)
      (c p) v = 1 := congrArg Prod.snd hu
  rw [he.fderiv_eq, (P.hasFDerivAt.comp _ hf.differentiableAt.hasFDerivAt).fderiv] at hd
  change fderiv ℂ F (c p) v 0 = 1 at hd
  intro y
  refine ⟨y 0 • v,?_⟩
  change fderiv ℂ F (c p) (y 0 • v) = y
  rw [map_smul]
  funext j
  rw [Subsingleton.elim j 0,Pi.smul_apply,hd,smul_eq_mul,mul_one]

variable [T2Space T.X] [CompactSpace T.X]

/-- A finite basis of the evaluation kernel spans exactly the sections
that vanish at the fixed point. -/
theorem through_system (p : T.X) (i : T.L.data.I) :
    ∃ n : ℕ, ∃ s : Fin n → sec T.L.sheaf ⊤, ∀ t : sec T.L.sheaf ⊤,
      evalFrame T.L (T.L.data.localFrame i) p (T.L.data.fromSheaf ⊤ t) = 0 ↔
      ∃ c : H n, t = ∑ j, T.A.object.scalar (c j) • s j := by
  let _ := finite_global T.L
  let K := LinearMap.ker (evalFrame T.L (T.L.data.localFrame i) p)
  let n := Module.finrank ℂ K
  let _ : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  let B := Module.finBasis ℂ K
  let s := fun j : Fin n => (T.L.data.fromSheaf ⊤).symm (B j).val
  have hc (c : H n) : T.L.data.fromSheaf ⊤ (∑ j, T.A.object.scalar (c j) • s j) =
      K.subtype (B.equivFun.symm c) := by
    rw [map_sum, Module.Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul K.subtype]
    change c j • (T.L.data.fromSheaf ⊤) ((T.L.data.fromSheaf ⊤).symm (B j).val) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine ⟨n,s,fun t => ?_⟩
  constructor
  · intro ht
    let u : K := ⟨T.L.data.fromSheaf ⊤ t,LinearMap.mem_ker.mpr ht⟩
    refine ⟨B.equivFun u, (T.L.data.fromSheaf ⊤).injective ?_⟩
    rw [hc,LinearEquiv.symm_apply_apply]
    rfl
  rintro ⟨c,rfl⟩
  rw [hc]
  exact LinearMap.mem_ker.mp (B.equivFun.symm c).property

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.through_value
#print axioms KT3.CI.DP.Hilbert.through_jet
#print axioms KT3.CI.DP.Hilbert.through_system
