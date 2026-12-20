import ExteriorPairedFrames

/-! # Integration data using only single-chart choices

Every point of the closed exterior has a local normalized reading. Glue
over the union of all such domains and extend the result by a cutoff equal
to one near the exterior. Neither an overlap identity nor an auxiliary
cover of the full complement occurs in the hypotheses.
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


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

def ReadsInterior (C : Charts gx gy Ω P t) : Prop :=
  ∀ x ∈ Ω, ∃ K : PolarRead hi gx gy S C (C.a x) (C.z x),
    K.Normalized ∧ (C.F.C.chart (C.a x)).symm (C.z x) = x ∧ C.jac x = K.D.jac gx

def ReadsFaces (C : Charts gx gy Ω P t) : Prop :=
  ∀ x l, (C.F.C.chart (C.j x l)).symm (C.y x l) ∈ Ω ∧
    ∃ K : PolarRead hi gx gy S C (C.j x l) (C.y x l), K.Normalized ∧ K.OnFace u a

variable {hi gx gy S} {C : Charts gx gy Ω P t}

namespace PolarRead

omit [T2Space Y] in
private theorem read_inside {j z} (K : PolarRead hi gx gy S C j z)
    {x : X} (he : (C.F.C.chart j).symm z = x)
    {f : C.F.E → Form C.F.E (2*(q+1)+1)} (hf : f =ᶠ[𝓝 z] K.product u a) :
    ∃ (D : DisplayRead (line AX) C.F.E x) (J : D.Chart z)
      (U : Opens X) (e : (dualPresentation (idealBundle hi bx by')).Frame U)
      (h : D.a.val.base ≤ U) (r : Descent.Frame (sheaf i) U),
      K.D.jac gx = D.jac gx ∧ UnitaryTest D.a ∧
      DisplayRead.Chart.Inclusion D S.incl e h (eqn r) ∧
      f =ᶠ[𝓝 z] fun y =>
        wedge ((D.equation (eqn r) (J.φ y))⁻¹ • J.numerator e h a y) (J.test (antiForm bx u) y) := by
  subst x
  exact ⟨K.D,K.J,K.U,K.e,K.h,K.r,rfl,K.unitary,K.incl,hf⟩

end PolarRead

omit [T2Space Y] in
theorem ReadsInterior.extension (h : ReadsInterior hi gx gy S C)
    (ho : Ω ⊆ (Set.range i.val.base)ᶜ) (u : HolOne bx) (a : PoleForm hi bx by') :
    ∃ s : KT3.TubeTest C.F.C C.F.K (2*(q+1)+1),
      ∀ {j z} (K : PolarRead hi gx gy S C j z), K.Normalized →
        (C.F.C.chart j).symm z ∈ Ω →
        coordinate (C.F.C.chart j) (scalarForm C.F.C s.val) =ᶠ[𝓝 z] K.product u a := by
  let I := Σ j z, { K : PolarRead hi gx gy S C j z // K.Normalized }
  let B : I → LocalBranch C.F.E X (2*(q+1)+1) := fun r => r.2.2.val.branch u a
  have hg (r s : I) : (B r).Agrees (B s) :=
    r.2.2.val.agrees s.2.2.val u a (r.2.2.val.paired s.2.2.val r.2.2.property s.2.2.property)
  let U := { x : X | ∃ r, (B r).At x }
  have hu : IsOpen U := by
    rw [show U = ⋃ r, {x : X | (B r).At x} by ext; simp [U]]
    exact isOpen_iUnion fun r =>
      (B r).c.continuousOn.isOpen_inter_preimage (B r).c.open_source (B r).openT
  have hs : Ω ⊆ U := by
    intro x hx
    obtain ⟨K,hk,he,_⟩ := h x hx
    refine ⟨⟨_,_,⟨K,hk⟩⟩,?_⟩
    change (K.branch u a).At x
    have ha : (K.branch u a).At ((C.F.C.chart (C.a x)).symm (C.z x)) := by
      refine ⟨(C.F.C.chart (C.a x)).map_target K.target,?_⟩
      change C.F.C.chart (C.a x) ((C.F.C.chart (C.a x)).symm (C.z x)) ∈ K.domain
      rw [(C.F.C.chart (C.a x)).right_inv K.target,K.mem_domain K.J.center,he]
      exact ho hx
    exact (congrArg (K.branch u a).At he).mp ha
  obtain ⟨s,hgerm⟩ := cutoff_extension C.F.C C.F.K C.closed hu hs (LocalBranch.glue B)
    (fun j _ hy hx => LocalBranch.smooth_glue B hg (C.F.C.chart j)
      (C.F.C.modelCover.chart_smooth j) hy hx)
  refine ⟨s,?_⟩
  intro j z K hk hx
  exact (hgerm j z K.target hx).trans
    (LocalBranch.germ B hg ⟨j,z,⟨K,hk⟩⟩ ((K.mem_domain K.J.center).mpr (ho hx)))

omit [T2Space Y] in
theorem ReadsInterior.primitive (h : ReadsInterior hi gx gy S C)
    (ho : Ω ⊆ (Set.range i.val.base)ᶜ) (hf : ReadsFaces hi gx gy S u a C) :
    Nonempty (KahlerPrimitive hi gx gy S u a C) := by
  obtain ⟨s,hg⟩ := h.extension ho u a
  refine ⟨⟨scalarForm C.F.C s.val,?_,?_,?_⟩⟩
  · intro j y hy _
    exact (ANNS.ManifoldExteriorDerivative.coordinate_smooth C.F.C s.val j).contDiffAt
      ((C.F.C.chart j).open_target.mem_nhds hy)
  · intro x hx
    obtain ⟨K,hk,he,hj⟩ := h x hx
    refine ⟨K.target,he,?_⟩
    rw [hj]
    exact K.read_inside u a he (hg K hk (he.symm ▸ hx))
  · intro x l
    obtain ⟨hx,K,hk,ht⟩ := hf x l
    refine ⟨K.target,hx,?_⟩
    rw [(hg K hk hx).eq_of_nhds]
    exact K.face u a ht

variable (hi gx gy S)

def NormalizedCharts : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧ (∀ y, ρ (i.val.base y) = 0) ∧
    P.theta = Serre.Excision.density (E := line A) gy v.val θ.val ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ C : Charts gx gy (outside ρ t) P t,
      ReadsInterior hi gx gy S C ∧ ReadsFaces hi gx gy S u a C

variable {hi gx gy S u v a θ}

omit [T2Space Y] in
theorem NormalizedCharts.toKahlerPolarCharts (H : NormalizedCharts hi gx gy S u v a θ) :
    KahlerPolarCharts hi gx gy S u v a θ := by
  obtain ⟨ρ,P,hc,hp,hz,hr,he⟩ := H
  refine ⟨ρ,P,hc,hp,hz,hr,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  obtain ⟨C,h,hf⟩ := ht
  refine ⟨C,h.primitive u a ?_ hf⟩
  rintro x hx ⟨y,rfl⟩
  exact (not_le.mpr (show 0 < t from ht')) ((show t ≤ ρ (i.val.base y) from hx).trans_eq (hz y))

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.ReadsInterior.extension
#print axioms KT3.SerreRestriction.ReadsInterior.primitive
#print axioms KT3.SerreRestriction.NormalizedCharts.toKahlerPolarCharts
