import SliceIdentification
import SliceGrowth

/-! # From arbitrary rank-one inverse germs on the slices to all normal directions -/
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
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

open JetEquations ANNS.ChapterIII.PowerSeries

/-- Read the single entry in degree d+2 of a rank-one coefficient system. -/
def scalarEntry (G : Coefficients U (Fin 1)) (j : J) (p : Y) (d : ℕ) : ℂ :=
  blocks G j p d (0,⟨fun _ => d+2,by rw [scalar_indices]; exact Finset.mem_singleton_self _⟩)

theorem scalarEntry_family (F : Coefficients U (Fin (r+1))) (v : H r) (j : J) (p : Y) :
    scalarEntry (scalarFamily F v) j p = sliceCoeff F j p v := by
  funext d
  exact scalarFamily_blocks F v j p d _

namespace Selection
variable [T2Space Y] [ConnectedSpace Y] {T : Opens X} {q : ℕ}
    {bx : AX.Pure (q+1+(r+1))}
    (S : Selection D (q+1) T) (v : H r) (h : IsTransverse i bx D.s)
    (H' : IsSubmanifold AX (branch i D.s v))
    {F : Coefficients S.base (Fin (r+1))}

/-- An input on a single hypersurface. No coefficient from X occurs here. -/
def ScalarInput : Prop :=
  ∃ G, (S.diskCover v h H').Equations G ∧
    ∀ j, ∃ g, GermSums (closure (S.inner j : Set Y)) g (scalarEntry G j)

abbrev Points := Σ j : Fin S.count, ↥(closure (S.inner j : Set Y))

def Converges (F : Coefficients S.base (Fin (r+1))) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧
    (∀ (w : S.Points) d (a : Entries (Fin (r+1)) d), ‖blocks F w.1 w.2.val d a‖ ≤ B^(d+1)) ∧
    ∀ t : ℝ, 0 < t → B*t < 1 →
      NormalOn t (fun d (p : S.Points × H (r+1)) =>
        block (scalarCoeffs F p.1.1 p.1.2.val) (d+1) (WithLp.toLp 2 p.2)) ∧
      NormalOn t (fun d (p : S.Points × H (r+1)) =>
        Term (blocks F p.1.1 p.1.2.val d) p.2)

variable [CompactSpace Y]

theorem germs_on_slice (hi : ClosedEmbedding.Presentation i) (nt : NonTorsion i D.inv)
    (hf : S.main.Equations F) (hs : S.Restricted v h H' F)
    (hg : S.ScalarInput v h H') (j : Fin S.count) :
    ∃ g, GermSums (closure (S.inner j : Set Y)) g (fun p => sliceCoeff F j p v) := by
  obtain ⟨G,hG,hg⟩ := hg
  obtain ⟨g,hg⟩ := hg j
  rw [(S.disk_identification v h H' hi nt hf hs G).mp hG] at hg
  exact ⟨g,by simpa only [show scalarEntry (scalarFamily F v) j =
    fun p => sliceCoeff F j p v from funext (scalarEntry_family F v j)] using hg⟩

theorem convergence_on_slices (hi : ClosedEmbedding.Presentation i)
    (nt : NonTorsion i D.inv) (hf : S.main.Equations F)
    {Ω : Set (H r)} (ho : IsOpen Ω) (hn : Ω.Nonempty)
    (hg : ∀ v ∈ Ω, ∃ H' : IsSubmanifold AX (branch i D.s v),
      S.Restricted v h H' F ∧ S.ScalarInput v h H') :
    S.Converges F := by
  refine S.main.convergence_of_germs S.middle_cov nt (S.main.formal_of_equations hi hf)
    (I := S.Points) (fun w => w.1) (fun w => w.2.val) (fun w => S.inside _ w.2.property)
    (V := fun j => (S.inner j : Set Y)) (fun w => w.2.property) ho hn ?_
  intro v hv
  obtain ⟨H',hs,hg⟩ := hg v hv
  exact S.germs_on_slice v h H' hi nt hf hs hg

end Selection

end
end KT3.CI
#print axioms KT3.CI.scalarEntry_family
#print axioms KT3.CI.Selection.germs_on_slice
#print axioms KT3.CI.Selection.convergence_on_slices
