import SliceRadialFactor
import ANNS.ChapterIII.FiberAnchoredEstimate

/-! # Compatible inverse jets with a prescribed value in the resonant degrees -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open KT3.JetEquations KT3.FlatPicard

namespace K2
variable {ι : Type} [Fintype ι] [Nonempty ι] {N : Edges U Torus}
    {B : Coordinates N ι} {F : Coefficients U ι} {d : ℕ}
    {cov : iSup U = ⊤} {cl : Cech.Closed N} {j₀ : J} {p₀ : Y}

/-- A trivial twisting character allows a free parallel coefficient. -/
def Resonant (cov : iSup U = ⊤) (cl : Cech.Closed N) (d : ℕ) : Prop :=
  Cech.classOf cov (negative N (d+1)) (negative_closed cl (d+1)) = 0

def Centered (cov : iSup U = ⊤) (cl : Cech.Closed N) (j₀ : J) (p₀ : Y)
    (F : Coefficients U ι) : Prop :=
  ∀ d, Resonant cov cl d → blocks F j₀ p₀ d = 0

structure Stage (A : Atlas Y) (B : Coordinates N ι) (m : ℕ) where
  u : System J ι Y
  a : System J ι Y
  valid : OfType A B m u
  inv : Inverse A U u a

namespace Stage
def Follows (s : Stage A B m) (t : Stage A B (m+1)) : Prop :=
  ∀ j p, p ∈ U j → ∀ e, e < m → coeffAt (t.a j) p e = coeffAt (s.a j) p e

omit [Nonempty ι] in
theorem coherent {s : ∀ m, Stage A B m} (hs : ∀ m, Follows (s m) (s (m+1)))
    (hp : p ∈ U j) (hm : d < m) :
    coeffAt ((s m).a j) p d = coeffAt ((s (d+1)).a j) p d := by
  change d+1 ≤ m at hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (hs m j p hp d hm).trans ih

theorem diagonal (s : ∀ m, Stage A B m) (hs : ∀ m, Follows (s m) (s (m+1)))
    (hc : ∀ d, Resonant cov cl d → coeffAt ((s (d+1)).a j₀) p₀ d = 0) :
    ∃ F : Coefficients U ι, Formal A B F ∧ Centered cov cl j₀ p₀ F := by
  let F : Coefficients U ι := fun d q => coeffAt ((s (d+1)).a q.1) q.2.val d
  have key (j : J) (p : Y) (hp : p ∈ U j) (d : ℕ) :
      blocks F j p d = coeffAt ((s (d+1)).a j) p d := by
    rw [blocks,JetEquations.value,dite_eq_left hp]
  have hf : Holomorphic A F := by
    intro j p hp d a
    apply (coeff_good ((s (d+1)).inv j).1 hp d a).congr
    exact ((U j).isOpen.eventually_mem hp).mono fun y hy => congrFun (key j y hy d).symm a
  refine ⟨F,⟨hf,?_⟩,?_⟩
  · intro m
    obtain ⟨v,hv⟩ := inverse_system (trunc_tangent hf m)
    have ht := fun j => (hv j).1
    refine ⟨v,(s m).valid.transfer ht ?_,hv⟩
    intro j p hp
    refine close_near ((s m).valid.tangent j) (ht j) (fun y hy => ?_) hp
    refine inverse_contact (fun k => ((s m).inv k).1) (trunc_tangent hf m)
      ((s m).inv.swap (s m).valid.tangent) hv hy ?_
    unfold truncated
    have eq : ∀ d, d < m → blocks F j y d = coeffAt ((s m).a j) y d :=
      fun d hd => (key j y hy d).trans (coherent hs hy hd).symm
    rw [part_congr eq]
    exact coeff_fixed ((s m).inv j).1 hy m
  intro d hd
  by_cases h : p₀ ∈ U j₀
  · exact (key j₀ p₀ h d).trans (hc d hd)
  simp [blocks,JetEquations.value,h]

end Stage

end K2

end
end KT3.CI
#print axioms KT3.CI.K2.Stage.coherent
#print axioms KT3.CI.K2.Stage.diagonal
