import DPConnectKodaira

/-! # Connectedness of smooth ample cuts -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence RankDescent OrderedCech OrderedCech.Comparison

open AnalyticGeometry.Picard CategoryTheory.Limits
variable {X Y : TopCat.{0}} {A : Atlas X} {B : Atlas Y} {i : B.object ⟶ A.object}

theorem nonempty_of_ideal [Nonempty X] (hz : Subsingleton (Serre.Group A (sheaf i) 0)) :
    Nonempty Y := by
  have h₁ : Subsingleton (Hs (forgetIdeal i) 0) := by
      let e := Underlying.compare (sheaf i) 0
      constructor
      intro s t
      exact e.symm.injective (hz.elim _ _)
  let e := Sheaf.H.equiv₀ (forgetIdeal i) (isTerminalTop (α := Opens X))
  have h₂ : Subsingleton (sec (sheaf i) ⊤) := e.surjective.subsingleton
  by_contra hn
  have h1 : (1 : Sections A.object.space ⊤) ∈ (defining i).onOpen ⊤ := by
    apply (vanishing_iff _).mpr
    rintro z ⟨y,_⟩
    exact (hn ⟨y⟩).elim
  let s : sec (sheaf i) ⊤ := ⟨(1 : Sections A.object.space ⊤),h1⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact one_ne_zero (α := ℂ)
    (congrArg (fun t : sec (sheaf i) ⊤ => (show A.Ring ⊤ from t.val).val ⟨x,trivial⟩)
      (h₂.elim s 0))

theorem Cut.nonempty {S T : Stage} {n : ℕ}
    [CompactSpace T.X] [Nonempty T.X]
    (C : Cut S T (n+1)) (g : T.L.data.Metric) (hg : g.IsPositive) :
    Nonempty S.X :=
  nonempty_of_ideal (i := C.i) (C.ideal_vanish (Nat.zero_add (n+2)) (Nat.zero_lt_succ _) g hg)
end
end KT3.CI.DP
#print axioms KT3.CI.DP.nonempty_of_ideal
#print axioms KT3.CI.DP.Cut.nonempty
