import PoleExtension

/-! # Real differential form of the conjugate of a holomorphic one-form

The construction uses the trivial scalar frame and the actual Dolbeault
coefficient of the form. Its coordinate germ is independent of the chosen
residue patch. -/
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

variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}
variable (u : HolOne bx)

omit [SecondCountableTopology X] [CompactSpace X] [T2Space X] in
theorem trivial_transition (x : X) :
    Q.ambientScalar.coefficient R.ambientScalar 0 0 x = 1 := by
  let F := (ProductBundle.bundle AX 1).localFrame ()
  have hx : x ∈ (ProductBundle.bundle AX 1).U () := trivial
  change F.read x (F.write x (Pi.single 0 1)) 0 = 1
  rw [F.read_write hx,Pi.single_eq_same]

def scalarD : (line AX).data.Inside ⊤ := ⟨Q.ambientScalar,le_top⟩

def antiValue := pullLocal (φ Q j) 1 ((antiForm bx u).val (scalarD Q) 0)

omit [SecondCountableTopology X] [T2Space X] in
theorem anti_value_eq (hx : x ∈ domain Q j) :
    antiValue Q j u (chosen bx j x) = Q.ambientAnti x (linear Q j x) u := by
  rw [antiValue,pullLocal_value _ _ _ (derivative Q j hx), ResidueStalks.Patch.ambientAnti,
    Presentation.Form.point_eq _ Q.ambientScalar le_top hx.2]
  unfold φ
  rw [Function.comp_apply, (chosen bx j).left_inv hx.1]
  rfl

def antiBranch : letI := bx.charted
    LocalBranch (H (q+1+1)) X 1 := by
  letI := bx.charted
  exact {
    c := chosen bx j
    hc := chart_mem bx j
    T := T Q j
    openT := openT Q j
    target := fun _ h => h.1
    value := antiValue Q j u
    smooth := pullLocal_smooth _ _ (openT Q j) (smooth Q j)
      (fun _ h => Q.ambientScalar.to_domain h.2) }

omit [SecondCountableTopology X] [T2Space X] in
theorem anti_agrees :
    letI := bx.charted
    (antiBranch Q j u).Agrees (antiBranch R k u) := by
  let := bx.charted
  let := bx.real ∞
  intro z hz hx
  let x := (chosen bx j).symm z
  let e := τ bx j k
  have ht : z ∈ e.source := ⟨hz.1,hx.1⟩
  have hQ : z ∈ T Q j := hz
  have hR : e z ∈ T R k := hx.2
  have hg : (chosen bx k).symm (e z) = x := (chosen bx k).left_inv hx.1
  have ha : x ∈ Q.U := hQ.2
  have hb : x ∈ R.U := Set.mem_of_eq_of_mem hg.symm hR.2
  have hn : antiValue Q j u z = Q.ambientScalar.coefficient R.ambientScalar 0 0 x •
        FormPullback.pullback e (antiValue R k u) z :=
    pullLocal_change (V := line AX)
      _ (antiForm bx u) (scalarD Q) (scalarD R) ha hb (diff Q j hQ) (diff R k hR)
      (diff_τ bx j k ht) rfl (change_germ Q R j k hQ ht)
  rw [trivial_transition,one_smul] at hn
  exact hn

variable [Nonempty Y]

include hi in
theorem exists_anti (by' : A.Pure (q+1)) :
    letI := bx.charted
    letI := bx.real ∞
    ∃ η : TestForm bx 1, ∀ (Q : ResidueStalks.Patch i bx by') j {x}, x ∈ domain Q j →
      coordinate ((centers bx).chart j) (scalarForm (centers bx) η.val)
        =ᶠ[𝓝 ((centers bx).chart j x)] antiValue Q j u := by
  let := bx.charted
  let := bx.real ∞
  obtain ⟨η,h⟩ := realize (bx := bx) (by' := by') hi (fun r => antiBranch r.1 r.2 u)
    (fun _ _ => rfl) (fun r l => anti_agrees r.1 l.1 r.2 l.2 u)
    isClosed_univ (fun Q j _ hx _ => ⟨hx.1,memT Q j hx⟩)
  exact ⟨η,fun Q j _ hx => h Q j hx trivial⟩

def anti (by' : A.Pure (q+1)) : TestForm bx 1 :=
  Classical.choose (exists_anti hi u by')

theorem anti_germ (u : HolOne bx) (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    (hx : x ∈ domain Q j) :
    letI := bx.charted
    letI := bx.real ∞
    coordinate ((centers bx).chart j) (scalarForm (centers bx) (anti hi u by').val)
      =ᶠ[𝓝 ((centers bx).chart j x)] antiValue Q j u :=
  Classical.choose_spec (exists_anti hi u by') Q j hx

theorem anti_at (u : HolOne bx) (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    (hx : x ∈ domain Q j) :
    letI := bx.charted
    letI := bx.real ∞
    coordinate ((centers bx).chart j) (scalarForm (centers bx) (anti hi u by').val)
      ((centers bx).chart j x) = Q.ambientAnti x (linear Q j x) u :=
  (anti_germ hi u Q j hx).eq_of_nhds.trans (anti_value_eq Q j u hx)

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.trivial_transition
#print axioms KT3.SerreRestriction.PoleChart.anti_value_eq
#print axioms KT3.SerreRestriction.PoleChart.antiBranch
#print axioms KT3.SerreRestriction.PoleChart.anti_agrees
#print axioms KT3.SerreRestriction.PoleChart.exists_anti
#print axioms KT3.SerreRestriction.PoleChart.anti
#print axioms KT3.SerreRestriction.PoleChart.anti_germ
#print axioms KT3.SerreRestriction.PoleChart.anti_at
