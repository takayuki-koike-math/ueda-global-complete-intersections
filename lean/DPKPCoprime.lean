import DPKPCoprimeGlue

/-! # §2.2. The second cancellation for the fundamental system -/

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

open HolBundle.Presentation
open CurveIndex
variable {T : Stage}

theorem times_of_sheaf (s : sec T.L.sheaf ⊤) (k : ℕ) (u : sec (T.M k) ⊤) :
    times s k ((Line.power T.L k).data.fromSheaf ⊤ u) =
      (Line.power T.L (k+1)).data.fromSheaf ⊤
        (Cancel.mul (R := T.A.object) (Tensor.iso (Line.power T.L k).data T.L.data) u s) := by
  change productSection s k _ = _
  rw [productSection,AddEquiv.symm_apply_apply]
  rfl

theorem coprime_cancel [T2Space T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]
    (s t : sec T.L.sheaf ⊤) (hs : s ≠ 0) (c : Framing T.L.sheaf)
    (h : ∀ x, IsRelPrime ((Section.equations (R := T.A.object) c s).germ x)
      ((Section.equations (R := T.A.object) c t).germ x))
    (k : ℕ) (u v : Global (Line.power T.L (k+1)))
    (e : times t (k+1) u = times s (k+1) v) :
    ∃ z : Global (Line.power T.L k), times s k z = u := by
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  obtain ⟨a⟩ := (Framing.frames_iff (M := T.M k)).mpr (Line.power T.L k).rank
  obtain ⟨u,rfl⟩ := ((Line.power T.L (k+1)).data.fromSheaf ⊤).surjective u
  obtain ⟨v,rfl⟩ := ((Line.power T.L (k+1)).data.fromSheaf ⊤).surjective v
  rw [times_of_sheaf,times_of_sheaf] at e
  have he := ((Line.power T.L (k+1+1)).data.fromSheaf ⊤).injective e
  obtain ⟨z,hz⟩ := Cancel.global_solution (R := T.A.object)
    (Tensor.iso (Line.power T.L k).data T.L.data) a c T.A.manifold
    (Tensor.iso (Line.power T.L (k+1)).data T.L.data) s t hs h u v he
  refine ⟨(Line.power T.L k).data.fromSheaf ⊤ z,?_⟩
  rw [times_of_sheaf,hz]

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.times_of_sheaf
#print axioms KT3.CI.DP.Hilbert.coprime_cancel
