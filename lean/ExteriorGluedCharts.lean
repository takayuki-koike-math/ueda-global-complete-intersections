import ExteriorProductGlue
import PolarFace

/-! # A single smooth polar product from simultaneous local readings

No extension, primitive, smoothness of a quotient or differential identity
is included in the input. The atlas is independent of the representatives.
The boundary reading uses the transversal contraction of the numerator.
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


/-- The charts used in integration and an auxiliary cover of the complement.
The allowed readings need only agree as frames, without reference to forms. -/
structure PolarCover (C : Charts gx gy Ω P t) where
  allows : ∀ {j z}, PolarRead hi gx gy S C j z → Prop
  paired : ∀ {j z k w} {K : PolarRead hi gx gy S C j z} {L : PolarRead hi gx gy S C k w},
    allows K → allows L → K.Paired L
  cover : ∀ x ∉ Set.range i.val.base, ∃ j z, ∃ K : PolarRead hi gx gy S C j z,
    allows K ∧ (C.F.C.chart j).symm z = x
  read : ∀ x ∈ Ω, ∃ K : PolarRead hi gx gy S C (C.a x) (C.z x),
    allows K ∧ (C.F.C.chart (C.a x)).symm (C.z x) = x ∧ C.jac x = K.D.jac gx

namespace PolarCover
variable {hi gx gy S} {C : Charts gx gy Ω P t} (R : PolarCover hi gx gy S C)

def OnFaces (u : HolOne bx) (a : PoleForm hi bx by') : Prop :=
  ∀ x l, (C.F.C.chart (C.j x l)).symm (C.y x l) ∈ Ω ∧
    ∃ K : PolarRead hi gx gy S C (C.j x l) (C.y x l), R.allows K ∧ K.OnFace u a

def Index := Σ j z, { K : PolarRead hi gx gy S C j z // R.allows K }

def branch (u : HolOne bx) (a : PoleForm hi bx by') (r : R.Index) :
    LocalBranch C.F.E X (2*(q+1)+1) := r.2.2.val.branch u a

def ζ (u : HolOne bx) (a : PoleForm hi bx by') :
    Section (E := C.F.E) (M := X) (2*(q+1)+1) := LocalBranch.glue (R.branch u a)

omit [T2Space Y] in
theorem agrees (u : HolOne bx) (a : PoleForm hi bx by') (r s : R.Index) :
    (R.branch u a r).Agrees (R.branch u a s) :=
  r.2.2.val.agrees s.2.2.val u a (R.paired r.2.2.property s.2.2.property)

omit [T2Space Y] in
theorem smooth (u : HolOne bx) (a : PoleForm hi bx by') (j : C.F.C.Index) (y : C.F.E)
    (hy : y ∈ (C.F.C.chart j).target)
    (hx : (C.F.C.chart j).symm y ∉ Set.range i.val.base) :
    ContDiffAt ℝ ∞ (coordinate (C.F.C.chart j) (R.ζ u a)) y := by
  apply LocalBranch.smooth_glue _ (R.agrees u a) _ (C.F.C.modelCover.chart_smooth j) hy
  obtain ⟨k,z,K,hk,he⟩ := R.cover _ hx
  refine ⟨⟨k,z,⟨K,hk⟩⟩,?_⟩
  change (K.branch u a).At ((C.F.C.chart j).symm y)
  rw [← he]
  refine ⟨(C.F.C.chart k).map_target K.target,?_⟩
  change C.F.C.chart k ((C.F.C.chart k).symm z) ∈ K.domain
  rw [(C.F.C.chart k).right_inv K.target,K.mem_domain K.J.center,he]
  exact hx

omit [T2Space Y] in
theorem germ (u : HolOne bx) (a : PoleForm hi bx by') {j z}
    (K : PolarRead hi gx gy S C j z) (hk : R.allows K)
    (hx : (C.F.C.chart j).symm z ∉ Set.range i.val.base) :
    coordinate (C.F.C.chart j) (R.ζ u a) =ᶠ[𝓝 z] K.product u a :=
  LocalBranch.germ (R.branch u a) (R.agrees u a) ⟨j,z,⟨K,hk⟩⟩ ((K.mem_domain K.J.center).mpr hx)

omit [T2Space Y] in
private theorem read_at (u : HolOne bx) (a : PoleForm hi bx by') {j z}
    (K : PolarRead hi gx gy S C j z) (hk : R.allows K) {x : X}
    (he : (C.F.C.chart j).symm z = x) (hx : x ∉ Set.range i.val.base) :
    ∃ (D : DisplayRead (line AX) C.F.E x) (J : D.Chart z)
      (U : Opens X) (e : (dualPresentation (idealBundle hi bx by')).Frame U)
      (h : D.a.val.base ≤ U) (r : Descent.Frame (sheaf i) U),
      K.D.jac gx = D.jac gx ∧ UnitaryTest D.a ∧
      DisplayRead.Chart.Inclusion D S.incl e h (eqn r) ∧
      coordinate (C.F.C.chart j) (R.ζ u a) =ᶠ[𝓝 z] fun y =>
        wedge ((D.equation (eqn r) (J.φ y))⁻¹ • J.numerator e h a y) (J.test (antiForm bx u) y) := by
  subst x
  exact ⟨K.D,K.J,K.U,K.e,K.h,K.r,rfl,K.unitary,K.incl,R.germ u a K hk hx⟩

def primitive (u : HolOne bx) (a : PoleForm hi bx by') (ho : Ω ⊆ (Set.range i.val.base)ᶜ)
    (hf : R.OnFaces u a) : KahlerPrimitive hi gx gy S u a C where
  ζ := R.ζ u a
  smooth := R.smooth u a
  inside := by
    intro x hx
    obtain ⟨K,hk,he,hj⟩ := R.read x hx
    refine ⟨K.target,he,?_⟩
    rw [hj]
    exact R.read_at u a K hk he (ho hx)
  face := by
    intro x l
    obtain ⟨hx,K,hk,ht⟩ := hf x l
    refine ⟨K.target,hx,?_⟩
    rw [(R.germ u a K hk (ho hx)).eq_of_nhds]
    exact K.face u a ht

end PolarCover

def GluedPolarCharts : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧ (∀ y, ρ (i.val.base y) = 0) ∧
    P.theta = Serre.Excision.density (E := line A) gy v.val θ.val ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (C : Charts gx gy (outside ρ t) P t)
      (R : PolarCover hi gx gy S C), R.OnFaces u a

variable {hi gx gy S u v a θ}

omit [T2Space Y] in
theorem GluedPolarCharts.toKahlerPolarCharts
    (H : GluedPolarCharts hi gx gy S u v a θ) :
    KahlerPolarCharts hi gx gy S u v a θ := by
  obtain ⟨ρ,P,hc,hp,hz,hr,he⟩ := H
  refine ⟨ρ,P,hc,hp,hz,hr,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  obtain ⟨C,R,h⟩ := ht
  refine ⟨C,⟨R.primitive u a ?_ h⟩⟩
  rintro x hx ⟨y,rfl⟩
  exact (not_le.mpr (show 0 < t from ht')) ((show t ≤ ρ (i.val.base y) from hx).trans_eq (hz y))

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PolarCover.smooth
#print axioms KT3.SerreRestriction.PolarCover.germ
#print axioms KT3.SerreRestriction.PolarCover.primitive
#print axioms KT3.SerreRestriction.GluedPolarCharts.toKahlerPolarCharts
