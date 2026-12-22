import DPTProductRestrict

/-! # §2.1. Vanishing on a cut and cancellation in the graded pieces -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
open scoped Topology Classical TensorProduct
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open CurveIndex
variable {T : Stage}

open KT3.CI.DP.Hilbert.Graded
open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence
variable {S : Stage} {m n k : ℕ}

def along (T : Stage) (k : ℕ) {Y : Type} (i : Y → T.X) : Submodule ℂ (Rk T k) where
  carrier := {u | ∀ y, encode T k u (i y) = 0}
  zero_mem' _ := by rw [map_zero,Pi.zero_apply]
  add_mem' := by
    intro u v hu hv y
    rw [map_add,Pi.add_apply,hu,hv,add_zero]
  smul_mem' := by
    intro c u hu y
    rw [map_smul,Pi.smul_apply,hu,smul_zero]

theorem mem_along (T : Stage) (k : ℕ) {Y : Type} (i : Y → T.X) (u : Rk T k) :
    u ∈ along T k i ↔ ∀ y, encode T k u (i y) = 0 := Iff.rfl

theorem encoded_domain [T2Space T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]
    (u : Rk T m) (v : Rk T k) (hu : u ≠ 0)
    (h : ∀ x, encode T m u x * encode T k v x = 0) : v = 0 := by
  have he : gm u v = gm u (0 : Rk T k) := by
    apply encode_injective T (k+m)
    rw [encode_gm,map_zero,map_zero]
    exact funext h
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  have hn : secOf T m u ≠ 0 := fun hz => hu
    ((secOf T m).injective (hz.trans (map_zero _).symm))
  apply (secOf T k).injective
  apply Cancel.unique_solution (R := T.A.object) (powerIso (Graded.base T) k m)
    (cover (Graded.base T) k) (cover (Graded.base T) m) T.A.manifold (secOf T m u) hn
  rw [Framing.resM_id,← gm_sheaf,← gm_sheaf,he]

theorem exists_off_cut [ConnectedSpace T.X]
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n) :
    ∃ x : T.X, x ∉ Set.range C.i.val.base := by
  by_contra! h
  obtain ⟨p,_⟩ := h (Classical.arbitrary T.X)
  obtain ⟨U,a,hp,_,hs⟩ := C.simple p
  let x := C.i.val.base p
  let d := C.large.coord x
  let f := components (fun _ : Fin 1 => C.definingSection) a
  have eq : f ∘ d.symm =ᶠ[𝓝 (d x)] (fun _ => (0 : H 1)) := by
    filter_upwards [(d.tendsto_symm (C.large.mem x)).eventually
      (U.isOpen.eventually_mem hp)] with y hy
    obtain ⟨z,hz⟩ := h (d.symm y)
    change f (d.symm y) = 0
    rw [← hz]
    exact (C.simple.at_frame z a (hz.symm ▸ hy)).1
  obtain ⟨v,hv⟩ := hs (fun _ => 1)
  change fderiv ℂ (f ∘ d.symm) (d x) v = _ at hv
  rw [eq.fderiv_eq,fderiv_const_apply] at hv
  exact zero_ne_one (congrFun hv 0)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.along
#print axioms KT3.CI.DP.Hilbert.mem_along
#print axioms KT3.CI.DP.Hilbert.encoded_domain
#print axioms KT3.CI.DP.Hilbert.exists_off_cut
