import DPTView
import DPTFlagVanish

/-! # §2.2. Restricting the section series and preserving generation in degree m -/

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

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

variable {X : Type} {B : Series X} {S T : Stage} [CompactSpace T.X]
    {i : T.X → X} {m n : ℕ}

theorem View.step (v : View B T i)
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) (n+1))
    (L : HolBundle.Object S.A 1)
    (hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L)
    (hz : MiddleZero T (n+2))
    (hf : ∀ y : T.X, ∃ u : Rk T m, encode T m u y ≠ 0) :
    View B ⟨S.X,S.A,L⟩ (i ∘ C.i.val.base) ∧
      ∀ y : S.X, ∃ u : Rk (⟨S.X,S.A,L⟩ : Stage) m,
        encode (⟨S.X,S.A,L⟩ : Stage) m u y ≠ 0 := by
  constructor
  · intro k
    obtain ⟨f,hf',ef⟩ := v k
    obtain ⟨g,hg,eg⟩ := restrict_shift (T := T) C L hL k (hz.shift m k)
    exact ⟨g.comp f,hg.comp hf',fun u y => (eg (f u) y).trans (ef u (C.i.val.base y))⟩
  intro y
  obtain ⟨u,hu⟩ := hf (C.i.val.base y)
  obtain ⟨g,_,eg⟩ := restrict_shift (T := T) C L hL m (hz.shift m m)
  exact ⟨g u,mt (eg u y).mp hu⟩

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.View.step
