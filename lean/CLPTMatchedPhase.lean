import ANNS.ChapterIII.PolarNeighborhood
import ANNS.ChapterIII.UedaConnectedGauge
import CohomologyRestriction
import FlatExtensionClass
import FlatIdealUnit

/-! # Phases identifying two unitary cocycles on small connected patches -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 94000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
open IdealSequence HolBundle AnalyticGeometry.Potentials.FlatLines Descent Descent.Frame

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {J K : Type} {U : J → Opens Y} {V : K → Opens Y}

theorem connected_refine (A : Atlas Y) (j : Y → J) (k : Y → K)
    (hj : ∀ p, p ∈ U (j p)) (hk : ∀ p, p ∈ V (k p)) :
    ∃ T : Y → Opens Y, iSup T = ⊤ ∧ (∀ p, IsConnected (T p : Set Y)) ∧
      (∀ p, p ∈ T p) ∧ (∀ p, T p ≤ U (j p)) ∧ (∀ p, T p ≤ V (k p)) := by
  choose C ho hc hp hs using fun p =>
    A.connected_nhds ((U (j p) ⊓ V (k p)).isOpen.mem_nhds (show p ∈ U (j p) ⊓ V (k p) from ⟨hj p,hk p⟩))
  refine ⟨fun p => ⟨C p,ho p⟩,top_unique ?_,hc,hp,fun p _ hx => (hs p hx).1,
    fun p _ hx => (hs p hx).2⟩
  intro p _
  exact Opens.mem_iSup.mpr ⟨p,hp p⟩

theorem matched_phase (A : Atlas Y) (cov : iSup U = ⊤) (cv : iSup V = ⊤)
    (N : Edges U Torus) (M : Edges V Torus) (hn : Cech.Closed N) (hm : Cech.Closed M)
    (he : Cech.classOf cv M hm = Cech.classOf cov N hn)
    (j : Y → J) (k : Y → K) (hj : ∀ p, p ∈ U (j p)) (hk : ∀ p, p ∈ V (k p)) :
    ∃ (T : Y → Opens Y) (a : Y → Torus), (∀ p, p ∈ T p) ∧
      (∀ p, T p ≤ U (j p)) ∧ (∀ p, T p ≤ V (k p)) ∧
      ∀ p q y, y ∈ T p → y ∈ T q →
        transition M (k p) (k q) y * UedaEstimate.point (a q) =
          UedaEstimate.point (a p) * transition N (j p) (j q) y := by
  obtain ⟨T,ct,hc,hp,h₁,h₂⟩ := connected_refine A j k hj hk
  let l : OrderedCech.Refinement U T := ⟨j,h₁⟩
  let r : OrderedCech.Refinement V T := ⟨k,h₂⟩
  have h := ((Cech.refine_class r cv ct M hm).trans he).trans
    (Cech.refine_class l cov ct N hn).symm
  obtain ⟨a,ha⟩ := adjust_of_equal ct hc (Cech.refine_closed r hm) (Cech.refine_closed l hn) h
  refine ⟨T,a,hp,h₁,h₂,?_⟩
  intro p q y hy hz
  have eq := adjust_compatible (OrderedCech.pull (GX Y Torus).obj r 1 M) a p q y hy hz
  rw [ha,transition,transition,Cech.refine_value r M p q y hy hz,Cech.refine_value l N p q y hy hz] at eq
  exact eq

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.connected_refine
#print axioms KT3.CI.CLPT.matched_phase
