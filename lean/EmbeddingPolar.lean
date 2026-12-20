import HermitianPolar
import IdealRank
import SerreExcision

/-! # The image of a smooth hypersurface is negligible for the ambient metric. -/
open CategoryTheory TopologicalSpace Filter MeasureTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry Dimension
open scoped Classical Topology
namespace KT3.IdealSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5800
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [PreconnectedSpace X] [T2Space X] [SecondCountableTopology X]
  {A : Atlas X} {B : Atlas Y} {d : ℕ}
  {i : B.object ⟶ A.object} (hi : ClosedEmbedding.Presentation i)
  (bx : A.Pure (d+1)) (by' : B.Pure d)

include hi bx by' in
theorem image_polar : A.Pluripolar (Set.range i.val.base) := by
  have hd := image_hypersurface hi fun y =>
    (bx _).trans (congrArg Nat.succ (by' y).symm)
  refine (Atlas.analytic_polar ((atlas_iff A).mp hd.2.1) ?_).pluripolar
  intro x
  by_contra! h
  have hall : Set.range i.val.base = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun y => h y (isPreconnected_univ.subset_connectedComponent (Set.mem_univ x) (Set.mem_univ y))
  obtain ⟨y, _⟩ := show x ∈ Set.range i.val.base from hall.symm ▸ Set.mem_univ x
  have he := image_germ_dimension hi y
  rw [hall, show setGerm A.object (i.val.base y) Set.univ = ⊤ from rfl,
    germ_top_dim (example_2_31_i A.manifold), smooth (A.modeledAt _), by' y] at he
  have hn : A.dim (i.val.base y) = d := Nat.cast_injective he
  exact Nat.succ_ne_self d ((bx _).symm.trans hn)

variable [CompactSpace X] {bx} (g : Fundamental.Metric bx)

include hi by' in
theorem image_ae_outside :
    let _ := borel X
    ∀ᵐ x ∂Serre.Excision.volume g, x ∉ Set.range i.val.base := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  exact HodgeVolume.ae_outside_polar g (image_polar hi bx by')

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.image_polar
#print axioms KT3.IdealSequence.image_ae_outside
