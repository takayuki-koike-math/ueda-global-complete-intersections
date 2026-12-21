import PreparedBand

/-! # The fixed Laurent chart, smooth partition and transverse coordinates -/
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
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [T2Space Y] {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

variable [Fintype J] [SecondCountableTopology X]
    {hi gx} {gy : Fundamental.Metric by'} {V : Submodule ℂ (Space gy)}
    (lift : V →ₗ[ℂ] HolOne bx) (E : Equations bx by' i F) (p : Y)
variable {lift E p}
namespace Prepared
variable (D : Prepared hi gx gy lift E p)

omit [SecondCountableTopology X] in
theorem zero_iff {l : J} (hl : l ∈ E.active (hi := hi) p)
    {z : H (q+1+1)} (hz : z ∈ D.B.domain) :
    D.C.w l (PoleChart.φ D.C.R D.C.j₀ z) = 0 ↔
      (PoleChart.chosen bx D.C.j₀).symm z ∈ range (i.val.base : Y → X) := by
  let := bx.charted
  rw [← D.C.read_w l hl z (D.sub hz)]
  exact E.zero l _ ((D.fixed z hz).1 l hl)

def idx (l : J) := if l ∈ E.active (hi := hi) p then l else D.C.k

omit [SecondCountableTopology X] in
theorem idx_mem (l : J) : D.idx l ∈ E.active (hi := hi) p := by
  unfold idx
  split
  · assumption
  · exact D.C.active

omit [SecondCountableTopology X] in
theorem idx_of {l : J} (hl : l ∈ E.active (hi := hi) p) : D.idx l = l :=
  ite_eq_left hl

def data : AdaptedLaurent F (H (q+1+1)) := by
  let := bx.charted
  let := bx.real ∞
  have h := open_dense hi by' D.C.j₀ D.B.open_domain (fun _ hz => (D.target hz).1)
  refine {
    U := D.B.domain
    V := regularSet i bx D.C.j₀ D.B.domain
    ho := D.B.open_domain
    conn := D.B.connected
    nonempty := ⟨_,D.B.origin⟩
    hv := h.1
    sub := inter_subset_left
    dense := h.2
    k := D.C.k
    origin := p
    mem := E.trace _ p (E.active_mem p D.C.active)
    active := E.active (hi := hi) p
    χ := fun l => (E.partition (hi := hi)).χ l ∘ (PoleChart.chosen bx D.C.j₀).symm
    weight := fun l _ => ((E.partition (hi := hi)).coordinate l
      (PoleChart.chart_mem bx D.C.j₀)).mono (fun _ hz => (D.target hz).1)
    partition := fun z hz => (D.fixed z hz.1).2.2
    n := q+1+1
    z := PoleChart.φ D.C.R D.C.j₀
    smoothz := (PoleChart.smooth D.C.R D.C.j₀).mono D.target
    base := D.C.base
    baseHol := fun l hl z hz => D.C.baseHol l hl z (D.sub hz.1)
    maps := ?_
    w := D.C.w ∘ D.idx
    eqn := fun l z hz => D.C.eqn (D.idx l) z (D.sub hz)
    away := fun l _ hz => mt (D.zero_iff (D.idx_mem l) hz.1).mp hz.2
    ratio := D.C.ratio ∘ D.idx
    ratioHol := fun l z hz => D.C.ratioHol (D.idx l) z (D.sub hz)
    ratioEq := ?_
    R := D.C.quotient
    quotientHol := fun t l hl z hz => D.C.quotientHol t l hl z (D.sub hz)
    glue := ?_ }
  intro l hl z hz
  rw [← D.C.read_base l hl z (D.sub hz.1)]
  exact E.maps l _ ((D.fixed z hz.1).1 l hl)

  · intro l z hz
    simp only [Function.comp_apply,D.idx_of D.C.active]
    exact D.C.ratioEq (D.idx l) z (D.sub hz.1)
  · intro t l hl z hz
    simp only [Function.comp_apply,D.idx_of D.C.active,D.idx_of hl]
    exact D.C.glue t l hl z (D.sub hz.1) hz.2

theorem transverse (l : J) (hl : l ∈ D.data.active) :
    Nonempty (D.data.Coordinates l (AxisSequence.axis i D.C.j₀ D.data)) := by
  obtain ⟨c,hc,hhol,he⟩ := D.C.transverse l hl
  refine D.data.coordinates_of_chart l _ D.B.origin c hc hhol ?_ ?_
  · intro z hz
    change D.C.w (D.idx l) _ = _
    rw [D.idx_of hl]
    exact he z hz
  intro z hz hn
  exact ⟨hz,fun e => hn ((D.zero_iff (D.idx_mem l) hz).mpr e)⟩

theorem vanishes (l : J) (_hl : l ∈ D.data.active) :
    D.data.w l (D.data.z (AxisSequence.axis i D.C.j₀ D.data)) = 0 := by
  apply (D.zero_iff (D.idx_mem l) D.B.origin).mpr
  exact ⟨p,((PoleChart.chosen bx D.C.j₀).left_inv D.C.mem.1).symm⟩

theorem shared (l : J) (hl : l ∈ D.data.active) : D.data.origin ∈ O l :=
  E.trace l p (E.active_mem p hl)

end Prepared

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Prepared.data
#print axioms KT3.SerreRestriction.StepTwo.Prepared.transverse
#print axioms KT3.SerreRestriction.StepTwo.Prepared.vanishes
