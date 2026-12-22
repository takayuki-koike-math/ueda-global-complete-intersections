import DPTChain
import DPTDimension
import DPTKernel
import DPTRealizePair

/-! # §2.2. The third fundamental equation on a degree-one threefold -/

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
open AnalyticGeometry KodairaEmbedding ComplexTangent Down.Bertini

variable {T : Stage}
variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- Pass the auxiliary sequence through each of the first two fundamental
equations. The remaining pair and the linear dimension bound imply
cancellation of the third equation in every degree. -/
theorem third_of_chain (b : T.A.Pure 3) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = 2 • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)
    (s : Fin 3 → sec T.L.sheaf ⊤) (hc : Complete s)
    (H : ∀ᶠ m in atTop, Chain (system T) m 4 ⊥) :
    ∀ k, ∀ u : Rk T k, times (s 2) k u ∈ part s 2 (k+1) → u ∈ part s 2 k := by
  have hs (i : Fin 3) : coordSec (s i) ∈ (system T).R 1 := coordSec_mem (s i)
  have h₀ := empty_ideal (system T)
  have h₁ : IdealOn (system T) (oneCut s) := h₀.cut (hs 0)
  have h₂ : IdealOn (system T) (twoCut s) := h₁.cut (hs 1)
  refine reg_three s (third_regular h₂ (hs 2) (const_mem T 1) (third_nonzero s hc) ?_ ?_)
  · obtain ⟨C,hC⟩ := two_bound b hm hp he hd s hc
    exact ⟨C,fun k => (dim_two s k).trans_le (hC k)⟩
  filter_upwards [H,eventually_gt_atTop 0] with l hl hpos
  have first : Chain (system T) l 3 (oneCut s) :=
    lose_one h₀ hpos (hs 0) 3 (reg_one s hc) hl
  have second : Chain (system T) l 2 (twoCut s) :=
    lose_one h₁ hpos (hs 1) 2 (reg_two s (second_all (r := 1) b hm hp hd s hc)) first
  obtain ⟨p,hp',rp,q,hq,rq,_⟩ := second
  exact ⟨p,hp',q,hq,rp,rq⟩

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.third_of_chain
