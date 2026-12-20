import ExteriorLocal
import ExteriorCutoff
import ExteriorCharts
import SerreBoundary

/-! # A polar representative on the exterior gives the Serre collar

The two currents are evaluated on arbitrary test forms by Charts. One
section, defined smoothly away from the divisor, supplies the representative
for both. The values on the divisor do not affect either integral.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1060000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 7000

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {AX : ANNS.ChapterIII.ComplexGeometry.Atlas X}
    {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y}
    {q : ℕ} {bx : AX.Pure (q+1+1)} {b : A.Pure (q+1)}
    {gx : Fundamental.Metric bx} {gy : Fundamental.Metric b}
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ} {V : Object AX 1}
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

/-- The local polar lift and the boundary trace are two readings of ζ.
The top coefficient is specified on a whole paired frame, independently
of the particular representative. -/
structure Charts.Primitive (C : Charts gx gy Ω P t)
    (u : V.data.Form ⊤ 0 1)
    (w : (Presentation.Dual.bundle V.data).data.Form ⊤ (q+1+1) (q+1)) where
  U : Set X
  openU : IsOpen U
  sub : Ω ⊆ U
  ζ : Section (E := C.F.E) (M := X) (2*(q+1)+1)
  smooth : ∀ j y, y ∈ (C.F.C.chart j).target → (C.F.C.chart j).symm y ∈ U →
    ContDiffAt ℝ ∞ (coordinate (C.F.C.chart j) ζ) y
  inside : ∀ x ∈ Ω,
    C.z x ∈ (C.F.C.chart (C.a x)).target ∧
    (C.F.C.chart (C.a x)).symm (C.z x) = x ∧
    ∃ D : DisplayRead V C.F.E x, C.jac x = D.jac gx ∧
      Nonempty (LocalLift D u w (coordinate (C.F.C.chart (C.a x)) ζ) (C.z x))
  face : ∀ x l,
    C.y x l ∈ (C.F.C.chart (C.j x l)).target ∧
    (C.F.C.chart (C.j x l)).symm (C.y x l) ∈ Ω ∧
    ∃ (γ : Form C.F.E (2*q+1)) (β : Form C.F.E 1),
      coordinate (C.F.C.chart (C.j x l)) ζ (C.y x l) =
        wedge ((P.w x (t • Normal.dir l))⁻¹ • left (C.T x l).dw γ) β ∧
      (C.T x l).u = wedge γ β

omit [T2Space Y] in
theorem Charts.primitiveComparison (C : Charts gx gy Ω P t)
    {u : V.data.Form ⊤ 0 1}
    {w : (Presentation.Dual.bundle V.data).data.Form ⊤ (q+1+1) (q+1)}
    (R : C.Primitive (V := V) u w) :
    Nonempty (Comparison Ω (2*(q+1)) (Serre.Excision.away (E := V) gx u w Ω)
      (radial gy P t)) := by
  obtain ⟨s,hs⟩ := cutoff_extension C.F.C C.F.K C.closed R.openU R.sub R.ζ R.smooth
  refine ⟨C.comparison (V := V) u w s ?_ ?_⟩
  · intro x hx
    obtain ⟨hz,he,D,hj,⟨L⟩⟩ := R.inside x hx
    have hg := hs (C.a x) (C.z x) hz (he.symm ▸ hx)
    have hd : coordinate (C.F.C.chart (C.a x))
        (scalarForm C.F.C (testDCLM C.F.C C.F.K s).val) (C.z x) =
        extDeriv (coordinate (C.F.C.chart (C.a x)) (scalarForm C.F.C s.val)) (C.z x) :=
      smoothD_coordinate C.F.C s.val (C.a x) hz
    rw [hd, hg.extDeriv_eq, hj]
    exact L.density gx
  · intro x l
    obtain ⟨hy,hΩ,γ,β,he,hu⟩ := R.face x l
    rw [(hs (C.j x l) (C.y x l) hy hΩ).eq_of_nhds, he, hu]
    exact polar_boundary _ _ _ _

end
end KT3.SerreTube

namespace KT3.SerreRestriction
open CategoryTheory Filter Topology
open ANNS.ChapterIII.ComplexGeometry HolBundle
open StructureDual SerreTube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7900

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {b : A.Pure (q+1)}
    {gx : Fundamental.Metric bx} {gy : Fundamental.Metric b}

omit [T2Space Y] in
theorem collar_of_charts {i : A.object ⟶ AX.object} {u : Anti AX} {v : Anti A}
    {w : dualCycle bx} {θ : dualCycle b} {ρ : X → ℝ} {P : Normal.Patch Y (q+1)}
    (hc : Continuous ρ) (hp : ∀ x, x ∉ Set.range i.val.base → 0 < ρ x)
    (hr : P.theta = Serre.Excision.density (E := line A) gy v.val θ.val)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ C : Charts gx gy (outside ρ t) P t,
      Nonempty (C.Primitive (V := line AX) u.val w.val)) :
    Collar gx gy i u v w θ := by
  refine ⟨ρ, hc, hp, P, hr, ?_⟩
  filter_upwards [he] with t ht
  obtain ⟨C,⟨R⟩⟩ := ht
  exact C.primitiveComparison R

end
end KT3.SerreRestriction
#print axioms KT3.SerreTube.Charts.primitiveComparison
#print axioms KT3.SerreRestriction.collar_of_charts
