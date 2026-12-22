import DPDegreeSource
import ANNS.ChapterIII.CurvePointClass
import ANNS.ChapterIII.SurfaceIntegralClass

/-! # §5. A smooth cut represents the first Chern class of the polarization -/
open CategoryTheory Set Function Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open AnalyticGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Degree
noncomputable section

open CurveIndex Principal Descent Cartier Cartier.Twist

theorem ideal_single {R : LocRingSpC} (h : IsComplexManifold R) (P : Weil.Component R) :
    Intersection.idealOf h (Modification.single_effective P) = vanishing R P.val := by
  let e := Modification.single_effective P
  have hs : (Intersection.idealOf h e).support = P.val :=
    (Intersection.ideal_support_eq h e).trans (Modification.single_support P)
  apply DefiningIdeal.ext_stalk
  intro x
  by_cases hx : x ∈ P.val
  · have he := Intersection.sole_power h e P hx (fun Q hQ _ => by
      by_contra hn
      exact hQ (ite_eq_right hn))
    rw [single_apply,ite_eq_left rfl,Int.toNat_one,pow_one] at he
    exact he
  have h₁ : x ∉ (Intersection.idealOf h e).support := by rwa [hs]
  have h₂ : x ∉ (vanishing R P.val).support := by rwa [support_vanishing P.property.1]
  exact (not_ne_iff.mp h₁).trans (not_ne_iff.mp h₂).symm

open KT3.IdealSequence Integration Principal Components Resolution
variable {S T : Stage} {n : ℕ} (C : Cut S T n)
    [T2Space S.X] [SecondCountableTopology S.X]
    [T2Space T.X] [SecondCountableTopology T.X]

variable [ConnectedSpace S.X]

theorem divisor_class : Line.cl T.L = lineOf T.A.manifold (divisor C) := by
  let D := ofWeil T.A.manifold (divisor C)
  let he := Intersection.effective T.A.manifold (Modification.single_effective (prime C))
  have hi : KT3.IdealSequence.sheaf C.i ≅ Cartier.Twist.sheaf D⁻¹ :=
    eqToIso (congrArg DefiningIdeal.asModule (ideal_single T.A.manifold (prime C)).symm) ≪≫
      idealIso he
  have hL : Line.cl T.L = -lineClass (KT3.IdealSequence.sheaf C.i)
      (rank_one C.closed C.large C.small) :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  rw [hL,(class_eq_iff _ (Cartier.Twist.rank D⁻¹)).mpr ⟨hi⟩]
  change -pic D⁻¹ = pic D
  rw [pic_inv,neg_neg]

open Presentation ChernProduct DivisorMetric DivisorMetric.CompactSupport

variable [CompactSpace S.X] [CompactSpace T.X] [MeasurableSpace T.X] [BorelSpace T.X]

theorem top_divisor (G : Fundamental.Metric C.large) (g : T.L.data.Metric) :
    topNumber G (fun _ => ⟨T.L,g⟩) =
      divisorNumber (divisor C) C.large (compact C) (fun _ => ⟨T.L,g⟩) := by
  obtain ⟨d,hd⟩ := adapted_exists (divisor C) C.large (compact C)
  let u : Factor T.A := ⟨T.L,g⟩
  let w : Factor T.A := ⟨divisorBundle (divisor C),d⟩
  have h : cl u = cl w := cl_congr (example_2_31_i T.A.manifold) u w
    (congrArg _ ((divisor_class C).trans (lineOf_bundle T.A (divisor C))))
  let l := List.ofFn (fun _ : Fin n => u)
  have hh : List.ofFn (fun _ : Fin (n+1) => u) = u :: l := by rw [List.ofFn_succ]
  change (Trace.manifold G).number (List.ofFn (fun _ : Fin (n+1) => u)) = _
  rw [hh,(Trace.manifold G).head_congr l h]
  exact (ChernProduct.formula_204 (divisor C) (compact C) G hd _).symm

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.ideal_single
#print axioms KT3.CI.DP.Degree.divisor_class
#print axioms KT3.CI.DP.Degree.top_divisor
