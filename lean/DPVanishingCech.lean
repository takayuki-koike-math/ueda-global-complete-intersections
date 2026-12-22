import FlatTrivializations
import NormalNegativeEdge
import ANNS.ChapterIII.FiberTwistBoundary
import ANNS.ChapterIII.SerreSheafGroup
import JetVector

/-! # §5. Scalar obstruction classes and their solutions on the chosen cover -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet KT3.JetEquations KT3.FlatPicard
namespace KT3.CI.DP
noncomputable section
variable {Y : TopCat.{0}} {A : Atlas Y} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {N : Edges U Torus} {j k l : J} {p : Y} {m d : ℕ}

/-- The right-derived group and the ANNS Čech obstruction are computed
with the very same sheaf. No condition on higher intersections is needed. -/
theorem resolve (L : HolBundle.Object A 1) (cov : iSup U = ⊤)
    (cl : Cech.Closed N)
    (hL : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)
    (hz : Subsingleton (Serre.Group A L.sheaf 1))
    {w : J → J → Y → ℂ} (hw : Twist.HolPairs A U w) (hc : Twist.Relation N w) :
    Twist.Resolves A N w := by
  have h := FlatPicard.presents L cov cl hL
  apply (Twist.derived_zero A _ cov h hw hc).mp
  exact hz.elim _ _

omit [Nonempty ι] in
/-- Solve every coordinate of the homogeneous part of degree m+2.
Its transition is the inverse (m+1)-st power. -/
theorem solve_entries (L : HolBundle.Object A 1) (cov : iSup U = ⊤)
    (cl : Cech.Closed N)
    (hL : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)
    (hz : Subsingleton (Serre.Group A (Line.power (Line.dual L) (m+1)).sheaf 1))
    (w : J → J → Y → Entries ι m → ℂ)
    (hw : ∀ a, Twist.HolPairs A U (fun j k y => w j k y a))
    (hc : ∀ a, Twist.Relation (negative N (m+1)) (fun j k y => w j k y a)) :
    ∃ b : J → Y → Entries ι m → ℂ,
      (∀ j p, p ∈ U j → ∀ a, A.Good (fun y => b j y a) p) ∧
      ∀ j k p, p ∈ U j → p ∈ U k → ∀ a,
        (transition N j k p)⁻¹ ^ (m+1) * b k p a - b j p a = w j k p a := by
  let R := Line.power (Line.dual L) (m+1)
  have he : sheafI A.object (Cech.classOf cov (negative N (m+1))
      (negative_closed cl (m+1))) = Line.cl R := by
    rw [negative_character cov cl L hL,Line.dual_class,Line.power_class]
    unfold R
    rw [Line.power_class,Line.dual_class,smul_neg]
  choose f hf hf' using fun a =>
    resolve R cov (negative_closed cl (m+1)) he hz (hw a) (hc a)
  refine ⟨fun j p a => f a j p,fun j p hp a => hf a j p hp,?_⟩
  intro j k p hj hk a
  exact (negative_transition N (m+1) j k p ▸ hf' a j k p hj hk)

end
end KT3.CI.DP
#print axioms KT3.CI.DP.resolve
#print axioms KT3.CI.DP.solve_entries
