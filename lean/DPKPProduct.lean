import DPKPProductTimes

/-! # §2.2. Local divisibility of a section multiplied by a fundamental section -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding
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

open HolBundle.Presentation
open RankDescent (pureTensor)
variable {T : Stage}

theorem sectionAt_coord (s : sec T.L.sheaf ⊤) {W V : Opens T.X}
    (a : Descent.Frame T.L.sheaf W) (h : V ≤ W) (z : V) :
    sectionAt T.L s z.val = components (fun _ : Fin 1 => s) a z.val 0 •
      T.L.data.predicate.ev (vec a h 1) z := by
  have hs : resM (show V ≤ ⊤ from le_top) s =
      val a h (resM le_top s) • vec a h 1 := by
    rw [← map_smul,smul_eq_mul,mul_one,vec_val]
  rw [components_val _ _ h z]
  let d : T.A.Ring V := val a h (resM le_top s)
  exact (congrArg (fun v : sec T.L.sheaf V => T.L.data.predicate.ev v z) hs).trans
    (congrArg (fun c : ℂ => c • T.L.data.predicate.ev (vec a h 1) z) (Atlas.value d z).symm)

theorem times_local {p : T.X} (s : sec T.L.sheaf ⊤) (k : ℕ)
    (u : Global (Line.power T.L k)) {W : Opens T.X} (a : Descent.Frame T.L.sheaf W)
    (hw : p ∈ W) {U : Opens T.X} (e : (Line.power T.L (k+1)).data.Frame U)
    (hu : p ∈ U) : ∃ f : T.X → ℂ, T.A.Good f p ∧ ∀ᶠ y in 𝓝 p,
      evalFrame (Line.power T.L (k+1)) e y (times s k u) =
        components (fun _ : Fin 1 => s) a y 0 * f y := by
  obtain ⟨q,rfl⟩ := ((Line.power T.L k).data.fromSheaf ⊤).surjective u
  let V := W ⊓ U
  have h : V ≤ W := inf_le_left
  have h' : V ≤ U := inf_le_right
  have hp : p ∈ V := ⟨hw,hu⟩
  let v := vec a h 1
  let r : sec (Line.power T.L (k+1)).sheaf V :=
    (Tensor.iso (Line.power T.L k).data T.L.data).hom.val.app (op V)
      (pureTensor (resM le_top q) v)
  let d : T.A.Ring V := readSection (Line.power T.L (k+1)) e h' r 0
  refine ⟨Atlas.extend d,Atlas.extend_good d hp,?_⟩
  filter_upwards [V.isOpen.eventually_mem hp] with y hy
  let z : V := ⟨y,hy⟩
  have hr : d.val z = e.read y
      (ev (Line.power T.L k) y ((Line.power T.L k).data.fromSheaf ⊤ q) ⊗ₜ[ℂ]
        T.L.data.predicate.ev v z) 0 :=
    congrArg (fun w => e.read y w 0)
      (Tensor.iso_pure (Line.power T.L k).data T.L.data (resM le_top q) v z)
  change e.read y (ev (Line.power T.L (k+1)) y
    (times s k ((Line.power T.L k).data.fromSheaf ⊤ q))) 0 = _
  rw [times_value,sectionAt_coord s a h z,TensorProduct.tmul_smul,map_smul,
    Pi.smul_apply,smul_eq_mul,Atlas.extend_eq d z,hr]

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.sectionAt_coord
#print axioms KT3.CI.DP.Hilbert.times_local
