import DPTRealizePairRegular

/-! # §2.1. The third member does not belong to the degree-one span of the first two -/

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

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down.Bertini KT3.CI.DP.Hilbert.Graded


variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [ConnectedSpace T.X]
    (s : Fin 3 → sec T.L.sheaf ⊤)

/-- Degree zero consists of constants. Any relation in the second cut in
degree one would therefore contradict uniqueness of basis coefficients. -/
theorem third_nonzero (hc : Complete s) : coordSec (s 2) ∉ twoCut s 1 := by
  intro h
  change coordSec (s 2) ∈ cut (system T) (oneCut s) 1 (coordSec (s 1)) (0+1) at h
  obtain ⟨f,hf,he⟩ := cut_add.mp h
  change _ ∈ cut (system T) ⊥ 1 (coordSec (s 0)) (0+1) at he
  obtain ⟨g,hg,he'⟩ := cut_add.mp he
  obtain ⟨a,rfl⟩ := (encode_zero_range T g).mp hg
  obtain ⟨b,rfl⟩ := (encode_zero_range T f).mp hf
  change coordSec (s 2) - coordSec (s 1) * (fun _ => b) - coordSec (s 0) * (fun _ => a) = 0 at he'
  have hl := sub_eq_iff_eq_add.mp (sub_eq_zero.mp he')
  have hs : s 2 = T.A.object.scalar a • s 0 + T.A.object.scalar b • s 1 := by
    apply read_injective (T := T) T.L (Graded.base T).frame
    funext x
    let e := (Graded.base T).frame (pick T x)
    let z := point T x
    change coordSec (s 2) x = coordValue e z _
    rw [hl,map_add,coordValue_scalar,coordValue_scalar]
    exact congrArg₂ (· + ·) (mul_comm _ a) (mul_comm _ b)
  have h₀ : s 2 = ∑ j : Fin 3, T.A.object.scalar (![a,b,0] j) • s j := by
    simp [Fin.sum_univ_succ]
    exact hs
  have h₁ : s 2 = ∑ j : Fin 3, T.A.object.scalar (![(0 : ℂ),0,1] j) • s j := by
    simp [Fin.sum_univ_succ]
  have hu : ![a,b,0] = ![(0 : ℂ),0,1] := (hc (s 2)).unique h₀ h₁
  exact zero_ne_one (congrFun hu 2)

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.third_nonzero
