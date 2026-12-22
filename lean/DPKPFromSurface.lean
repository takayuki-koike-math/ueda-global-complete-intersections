import DPKPSurface
import DPKPInduction

/-! # Starting the smooth-cut induction with the proved surface case -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open ComplexTangent Filter Set
open scoped Topology

/-- On surfaces, regularity of one section along the base is automatic. -/
theorem member_surface : OneMember 0 := by
  intro i hi
  have e : i = 0 := by omega
  subst i
  intro T _ _ _ _ b m hm hp he hd
  obtain ⟨p,hp',hs⟩ := Hilbert.point_surface (T := T) b hm hp (by simpa using he) hd
  obtain ⟨s,hc⟩ := Hilbert.system_of_numbers b hm hp he hd
  have hn : s 0 ≠ 0 := by
    let a : H (0+2) := fun j => if j = 0 then 1 else 0
    have hz : a ≠ 0 := fun h => by simpa [a] using congrFun h 0
    simpa [a,ite_smul] using hc.nonzero hz
  refine ⟨s 0,fun x hx => ?_⟩
  rw [(hp' x).mp hx]
  obtain ⟨W,a,hw,ho⟩ := hs _ hn
  exact ⟨W,a,hw,fun _ => ho⟩

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd

/-- For smooth cuts it now suffices to supply one member regular
along the base in dimensions three through the given dimension. -/
theorem point_of_higher_member
    (h : ∀ i, 0 < i → i ≤ r → ∀ {S : Stage} [T2Space S.X] [CompactSpace S.X]
      [SecondCountableTopology S.X] [ConnectedSpace S.X] (B : S.A.Pure (i+2)) {l : ℕ},
      0 < l → VeryAmple (Line.power S.L l) →
      -Line.cl (Tangent.canonical B) = (i+1) • Line.cl S.L →
      Degree.top (S := S) B = 1 →
      ∃ t : sec S.L.sheaf ⊤, ∀ p, Base S p → RegularAt B (fun _ : Fin 1 => t) p) :
    PointCondition b := by
  apply point_of_member b hm hp he hd
  intro i hi S _ _ _ _ B l hl hv hk ht
  by_cases h' : 0 < i
  · exact h i h' hi B hl hv hk ht
  exact member_surface i (by omega) B hl hv hk ht

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.member_surface
#print axioms KT3.CI.DP.Down.Bertini.point_of_higher_member
