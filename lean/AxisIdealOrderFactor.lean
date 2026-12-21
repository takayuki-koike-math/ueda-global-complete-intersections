import FirstOrderCoordinates

/-! # Local divisibility by a fixed ideal generator on a product cover -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open KT3.IdealSequence
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {j k : J} {p : Y}
open AnalyticGeometry Descent Descent.Frame

/-- A holomorphic germ vanishing on the hypersurface is divisible by the
chosen equation. The coordinate retraction compares the two neighborhoods. -/
theorem divides_at (hj : p ∈ U j) {g : X → ℂ} (hg : AX.Good g (i.val.base p))
    (hz : ∀ᶠ y in 𝓝 p, g (i.val.base y) = 0) :
    ∃ u : X → ℂ, AX.Good u (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), g x = u x * P.w j x := by
  have hp := (P.trace j p).mpr hj
  have ht : Tendsto (P.projectBase j) (𝓝 (show X from i.val.base p)) (𝓝 p) := by
    have h := (P.regular hp).1.tendsto
    rw [P.retract hj] at h
    exact h
  obtain ⟨D,hD,ho,hm⟩ := mem_nhds_iff.mp (((P.W j).isOpen.eventually_mem hp).and
    (hg.near.and (ht.eventually hz)))
  let T : Opens X := ⟨D,ho⟩
  have h : T ≤ P.W j := fun _ hx => (hD hx).1
  let f : AX.Ring T := ⟨fun x => g x.val,(Atlas.mem_iff AX T _).mpr
    ⟨g,fun _ hx => (hD hx).2.1,fun _ => rfl⟩⟩
  have hf : f ∈ (defining i).onOpen T := by
    apply (vanishing_iff _).mpr
    rintro ⟨x,hx⟩ ⟨y,rfl⟩
    rw [Atlas.value]
    have e : g (i.val.base (P.projectBase j (i.val.base y))) = 0 := (hD hx).2.2
    rw [P.retract ((P.trace j y).mp (h hx))] at e
    exact e
  let s : sec (sheaf i) T := ⟨f,hf⟩
  let r : AX.Ring T := val (P.frame j) h s
  refine ⟨Atlas.extend r,Atlas.extend_good r hm,?_⟩
  filter_upwards [T.isOpen.eventually_mem (show i.val.base p ∈ T from hm)] with x hx
  have e : g x = r.val ⟨x,hx⟩ * (eqn (P.frame j)).val ⟨x,h hx⟩ :=
    congrArg (fun u : AX.Ring T => u.val ⟨x,hx⟩) (eqn_multiple (P.frame j) h s)
  exact e.trans (congrArg₂ (·*·) (Atlas.extend_eq r ⟨x,hx⟩).symm
    (Atlas.extend_eq (eqn (P.frame j)) ⟨x,h hx⟩).symm)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.divides_at
