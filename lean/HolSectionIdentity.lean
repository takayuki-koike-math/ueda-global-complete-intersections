import ANNS.ChapterIII.HolomorphicSectionSpace
import FormIdentity

/-!
# Holomorphic coefficients and identity for actual global sections

The ANNS presentation supplies a holomorphic frame near each point.
Each scalar coefficient is holomorphic and the inverse frame detects
simultaneous vanishing on its whole open set.
-/

open TopologicalSpace Bundle Filter
open scoped Topology
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle

namespace KT3.Primitive
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    (P : Presentation A V r)

def evaluateSection (v : P.HolSections ⊤) (x : X) : V x := v.val ⟨x, trivial⟩

theorem section_faithful (v : P.HolSections ⊤) (h : ∀ x, evaluateSection P v x = 0) :
    v = 0 := by
  apply Subtype.ext
  funext x
  exact h x.val

theorem section_frames (v : P.HolSections ⊤) :
    LocalZeroSet A {x | evaluateSection P v x = 0} := by
  intro x
  obtain ⟨i, hi⟩ := P.cover x
  have good : P.Good (evaluateSection P v) x :=
    (P.section_criterion v.val (evaluateSection P v) (fun _ => rfl)).mp v.property x trivial
  refine ⟨r, fun a y => P.read i y (evaluateSection P v y) a,
    Atlas.good_pi.mp ((P.good_iff hi).mp good), ?_⟩
  filter_upwards [(P.U i).isOpen.eventually_mem hi] with y hy
  change evaluateSection P v y = 0 ↔ ∀ a, P.read i y (evaluateSection P v y) a = 0
  constructor
  · intro h a
    rw [h, map_zero]
    rfl
  · intro h
    have he : P.read i y (evaluateSection P v y) = 0 := funext h
    exact (P.write_read hy _).symm.trans ((congrArg (P.write i y) he).trans (map_zero _))

theorem section_identity [PreconnectedSpace X] (v : P.HolSections ⊤) {p : X}
    (h : ∀ᶠ x in 𝓝 p, evaluateSection P v x = 0) : v = 0 :=
  section_faithful P v (localZeroSet_identity A (section_frames P v)
    ⟨p, mem_interior_iff_mem_nhds.mpr h⟩)

end
end KT3.Primitive

#print axioms KT3.Primitive.evaluateSection
#print axioms KT3.Primitive.section_faithful
#print axioms KT3.Primitive.section_frames
#print axioms KT3.Primitive.section_identity