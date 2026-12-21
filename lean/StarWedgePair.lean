import ANNS.ChapterIII.SmoothL2Pairing

/-! # Equality of smooth L² pairings from equality of the paired base forms -/

namespace ANNS.ChapterIII.StarWedge
open TopologicalSpace Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Hodge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {A : Atlas X} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)] {P : Presentation A V r}
    {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (v w v' w' : P.MixedForm ⊤)
    (he : h.pair (starE g P ⊤ v) w = h.pair (starE g P ⊤ v') w')

include he in
theorem point_of_eq : point g h v w = point g h v' w' := by
  unfold point
  rw [he]

include he in
theorem l2_of_eq [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] :
    l2 g h v w = l2 g h v' w' := by
  unfold l2
  rw [point_of_eq g h v w v' w' he]

end
end ANNS.ChapterIII.StarWedge
#print axioms ANNS.ChapterIII.StarWedge.point_of_eq
#print axioms ANNS.ChapterIII.StarWedge.l2_of_eq
