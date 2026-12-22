import DPKPCommon
import DPKPCartierClass
import DPKPPencil
import DPKPIndependent

/-! # §2.2. The first two fundamental sections have relatively prime local equations -/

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

open CurveIndex Down.Bertini Cartier Cartier.Twist

theorem pair_coprime {R : LocRingSpC} [PreconnectedSpace R.space]
    (m : IsComplexManifold R) {M : CurveIndex.Mod R} (c : Framing M)
    (u v : sec M ⊤) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Section.divisor c u m hu ≠ Section.divisor c v m hv)
    (h : ∀ D : Cartier.Divisor R, Effective D → Effective (Section.divisor c u m hu / D) →
      D = 1 ∨ Section.divisor c u m hu / D = 1)
    (he : ∀ E : Cartier.Divisor R, Effective E → pic E = 0 → E = 1)
    (hp : pic (Section.divisor c u m hu) = pic (Section.divisor c v m hv)) :
    ∀ x, IsRelPrime ((Section.equations (R := R) c u).germ x)
      ((Section.equations (R := R) c v).germ x) := by
  refine coprime_of_unsplit m (Section.regular c u m hu) (Section.regular c v m hv)
    hne h ?_ hp
  intro D E _ hE he' hD
  apply he E hE
  rw [← he',hD,pic_one]

theorem second_cancel {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (h : ∀ A : Cartier.Divisor T.A.object, pic A = Line.cl T.L →
      ∀ D : Cartier.Divisor T.A.object, Effective D → Effective (A / D) →
        D = 1 ∨ A / D = 1) :
    ∀ᶠ k in atTop, ∀ u : Global (Line.power T.L k),
      times (s 1) k u ∈ part s 1 (k+1) → u ∈ part s 1 k := by
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  have hn (j : Fin (r+2)) : s j ≠ 0 := by
    let a : H (r+2) := fun i => if i = j then 1 else 0
    have hz : a ≠ 0 := fun e => by simpa [a] using congrFun e j
    simpa [a,ite_smul] using hc.nonzero hz
  obtain ⟨c⟩ := (Framing.frames_iff (M := T.L.sheaf)).mpr T.L.rank
  have hp (j : Fin (r+2)) :
      pic (Section.divisor (R := T.A.object) c (s j) T.A.manifold (hn j)) = Line.cl T.L :=
    Section.picard (R := T.A.object) c (s j) T.A.manifold (hn j) T.L.rank
  exact pencil_cancel s (hn 0) c (pair_coprime (R := T.A.object) T.A.manifold
    c (s 0) (s 1) (hn 0) (hn 1) (distinct_divisors s hc c (hn 0) (hn 1))
    (h _ (hp 0)) (fun E hE h₀ => effective_trivial (T := T) E hE h₀)
    ((hp 0).trans (hp 1).symm))

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.pair_coprime
#print axioms KT3.CI.DP.Hilbert.second_cancel
