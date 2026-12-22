import DPLowerSurj
import DPPositiveFlag
import DPFlagKodaira

/-! # §2.2. Compatible defining sections from the original polarized flag

Kodaira vanishing on each original stage of dimension at least two
allows one to choose global lifts of the sections defining the lower
members of the flag. There is no vanishing assumption on the elliptic
curve. The top tuple obtained in this way has the given curve as its
entire common zero locus and has full rank along it. -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))

def Vanishes : Prop := ∀ j : Fin (r+1),
  Subsingleton (Serre.Group (V j.succ).A (Line.trivial (V j.succ).A).sheaf 1)

variable (H₁ : Vanishes V)

def assemble : ∀ k, ∀ hk : k < r+2, Fin k → sec (V ⟨k,hk⟩).L.sheaf ⊤
  | 0,_ => Fin.elim0
  | k+1,hk =>
    let j : Fin (r+1) := ⟨k,Nat.lt_of_succ_lt_succ hk⟩
    (lift_tuple (cuts j) (H₁ j) (assemble k (Nat.lt_of_succ_lt hk))).choose

def of_vanishing : Sections V cuts where
  tuple := assemble V cuts H₁
  along k hk := by
    rw [assemble]
    exact (lift_tuple (cuts ⟨k,hk⟩) (H₁ ⟨k,hk⟩)
      (assemble V cuts H₁ k (Nat.lt_succ_of_lt hk))).choose_spec.some

variable [CompactSpace (V (Fin.last (r+1))).X]

include cuts in
theorem compact_level (j : Fin (r+2)) : CompactSpace (V j).X := by
  induction j using Fin.reverseInduction with
  | last => infer_instance
  | cast j ih =>
    let := ih
    have he : Topology.IsClosedEmbedding (show (V j.castSucc).X → (V j.succ).X from
        (cuts j).i.val.base) := (cuts j).closed.closed
    exact he.compactSpace

variable [Nonempty (V 0).X] (b : ∀ j, (V j).A.Pure (j.val+1))
    (h : (V (Fin.last (r+1))).L.data.Metric) (hp : h.IsPositive)
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)

include cuts b h hp he

theorem vanishing_of_polarization : Vanishes V := by
  intro j
  let := (cuts j).t2
  let := compact_level V cuts j.succ
  obtain ⟨a,ha⟩ := descend_positive V cuts h hp j.succ
  obtain ⟨u,hu⟩ := anticanonical_positive (b j.succ) (V j.succ).L a ha
    (k := j.val) (descend_index V b cuts he j.succ)
  exact anticanonical_vanish (b j.succ) u hu

theorem sections_of_polarization : Nonempty (Sections V cuts) :=
  ⟨of_vanishing V cuts (vanishing_of_polarization V cuts b h hp he)⟩

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.assemble
#print axioms KT3.CI.DP.Down.of_vanishing
#print axioms KT3.CI.DP.Down.compact_level
#print axioms KT3.CI.DP.Down.vanishing_of_polarization
#print axioms KT3.CI.DP.Down.sections_of_polarization
