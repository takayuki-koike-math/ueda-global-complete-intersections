import ExteriorKahler
import LocalSerreLifts

/-! # From a lifted Dolbeault representative to exterior Serre charts

The chart data concern the pole form a, the holomorphic test form and
the inclusion in local frames. The quotient W enters only through its
Dolbeault equation when constructing the exterior comparison.
-/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}

/-- One smooth section off the divisor, described by its quotient germ
in each interior chart and by its simple pole on each boundary frame. -/
structure KahlerPrimitive (C : Charts gx gy Ω P t) where
  ζ : Section (E := C.F.E) (M := X) (2*(q+1)+1)
  smooth : ∀ j y, y ∈ (C.F.C.chart j).target →
    (C.F.C.chart j).symm y ∉ Set.range i.val.base →
    ContDiffAt ℝ ∞ (coordinate (C.F.C.chart j) ζ) y
  inside : ∀ x ∈ Ω,
    C.z x ∈ (C.F.C.chart (C.a x)).target ∧
    (C.F.C.chart (C.a x)).symm (C.z x) = x ∧
    ∃ (D : DisplayRead (line AX) C.F.E x) (J : D.Chart (C.z x))
      (U : Opens X) (e : (dualPresentation (idealBundle hi bx by')).Frame U)
      (h : D.a.val.base ≤ U) (r : Descent.Frame (sheaf i) U),
      C.jac x = D.jac gx ∧ UnitaryTest D.a ∧
      DisplayRead.Chart.Inclusion D S.incl e h (eqn r) ∧
      coordinate (C.F.C.chart (C.a x)) ζ =ᶠ[𝓝 (C.z x)] fun y =>
        wedge ((D.equation (eqn r) (J.φ y))⁻¹ • J.numerator e h a y) (J.test (antiForm bx u) y)
  face : ∀ x l,
    C.y x l ∈ (C.F.C.chart (C.j x l)).target ∧
    (C.F.C.chart (C.j x l)).symm (C.y x l) ∈ Ω ∧
    ∃ (γ : Form C.F.E (2*q+1)) (β : Form C.F.E 1),
      coordinate (C.F.C.chart (C.j x l)) ζ (C.y x l) =
        wedge ((P.w x (t • Normal.dir l))⁻¹ • left (C.T x l).dw γ) β ∧
      (C.T x l).u = wedge γ β

/-- The choice of charts and the pole extension are independent of W. -/
def KahlerPolarCharts : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧ (∀ y, ρ (i.val.base y) = 0) ∧
    P.theta = Serre.Excision.density (E := line A) gy v.val θ.val ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ C : Charts gx gy (outside ρ t) P t,
      Nonempty (KahlerPrimitive hi gx gy S u a C)

variable {hi gx gy S u v a θ} {w : dualCycle bx}

def KahlerPrimitive.toPrimitive {C : Charts gx gy Ω P t}
    (R : KahlerPrimitive hi gx gy S u a C) (hx : gx.Kahler)
    (hw : S.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' a)
    (ho : Ω ⊆ (Set.range i.val.base)ᶜ) :
    C.Primitive (V := line AX) (antiCycle gx hx u).val w.val where
  U := (Set.range i.val.base)ᶜ
  openU := hi.closed.isClosed_range.isOpen_compl
  sub := ho
  ζ := R.ζ
  smooth := R.smooth
  inside := by
    intro x hx'
    obtain ⟨hz,he,D,J,U,e,h,r,hj,hc,hr,hs⟩ := R.inside x hx'
    exact ⟨hz,he,D,hj,⟨J.kahlerLift hi (ho hx') gx hx u hc S.incl e h r hr a w.val hw hs⟩⟩
  face := R.face

omit [T2Space Y] in
theorem KahlerPolarCharts.toPolarCharts
    (H : KahlerPolarCharts hi gx gy S u v a θ) (hx : gx.Kahler)
    (hw : S.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' a) :
    PolarCharts gx gy i (antiCycle gx hx u) v w θ := by
  obtain ⟨ρ,P,hc,hp,hz,hr,he⟩ := H
  refine ⟨ρ,P,hc,hp,hr,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  obtain ⟨C,⟨R⟩⟩ := ht
  refine ⟨C,⟨R.toPrimitive hx hw ?_⟩⟩
  rintro x hx' ⟨y,rfl⟩
  exact (not_le.mpr (show 0 < t from ht')) ((show t ≤ ρ (i.val.base y) from hx').trans_eq (hz y))

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.KahlerPrimitive.toPrimitive
#print axioms KT3.SerreRestriction.KahlerPolarCharts.toPolarCharts
