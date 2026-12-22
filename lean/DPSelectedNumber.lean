import DPLowerSelected
import DPTopNumber

/-! # Top self-intersection as the degree of the selected complete intersection -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

namespace Down

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} (P : Selected s) (b : T.A.Pure (r+2))

omit [SecondCountableTopology T.X] [ConnectedSpace T.X] in
theorem TopId.number {Z : Stage} [T2Space Z.X] [CompactSpace Z.X]
    {i : Z.A.object ⟶ T.A.object} (h : TopId T Z i) (bz : Z.A.Pure (r+2)) :
    Degree.top (S := Z) bz = Degree.top (S := T) b := by
  cases h
  rfl

theorem Selected.integral (tr : P.Transverse b) :
    Degree.top (S := T) b = (P.degree b : ℂ) := by
  let : ∀ j, T2Space (P.level b j).X := fun j => (P.row b j).t2
  let : ∀ j, CompactSpace (P.level b j).X := fun j => (P.row b j).compact
  let : ∀ j, SecondCountableTopology (P.level b j).X := fun j => (P.row b j).countable
  let : ∀ j, ConnectedSpace (P.level b j).X := fun j => (P.row b j).connected
  have e := integral_on_flag (P.level b) (P.cuts b tr) (fun j => (P.row b j).b) (Fin.last _)
  have eq := TopId.number (Z := P.level b (Fin.last (r+1))) b
    (P.top_id b) (P.row b (Fin.last _)).b
  exact eq.symm.trans e

theorem Selected.degree_one (tr : P.Transverse b) (h : Degree.top (S := T) b = 1) :
    P.degree b = 1 := by
  rw [P.integral b tr] at h
  exact_mod_cast h

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.TopId.number
#print axioms KT3.CI.DP.Down.Selected.integral
#print axioms KT3.CI.DP.Down.Selected.degree_one
