import CIOverlapType
import JetVectorNeighborhood

/-! # The correcting unit evaluated at the actual local inverse -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


namespace Cover
variable (P : Cover D n U) {b u : System J (Fin r) Y}

/-- Division by the normal variables is unnecessary, including on Y. -/
def evaluate (l : J → Y → H r → ℂ) (u : System J (Fin r) Y) (j : J) (x : X) : ℂ :=
  l j ((P.chart j).toProd x).1 (P.toAmbient u j x)

theorem evaluate_good (hu : Tangent A (U j) (u j)) (hp : p ∈ U j)
    {l : J → Y → H r → ℂ}
    (ha : AnalyticAt ℂ (fun z : H (A.chart p).dim × H r => l j ((A.chart p).e.symm z.1) z.2)
      ((A.chart p).e p,0)) : AX.Good (P.evaluate l u j) (i.val.base p) := by
  let B := P.chart j
  let c := (A.chart p).e
  let z : H (A.chart p).dim × H r := (c p,0)
  have hu' : AnalyticAt ℂ (localMap A p (u j)) z := (hu p hp).1
  have h0 : (z.1,localMap A p (u j) z) = z := by
    simp only [z,localMap,c,(A.chart p).e.left_inv (A.mem p),(hu p hp).2.1]
  have hc := ha.comp_of_eq (analyticAt_fst.prod hu') h0
  apply ((B.param hp).push _ hc).congr
  filter_upwards [(B.to_tendsto hp).eventually
    (continuousAt_fst.eventually (c.open_source.eventually_mem (A.mem p)))] with x hx
  change l j (c.symm (c (B.toProd x).1))
    (u j (c.symm (c (B.toProd x).1)) (B.toProd x).2) =
    l j (B.toProd x).1 (u j (B.toProd x).1 (B.toProd x).2)
  rw [c.left_inv hx]

def UnitGerms (u : J → X → H r) (l : J → X → ℂ) : Prop :=
  ∀ j p, p ∈ U j → AX.Good (l j) (i.val.base p) ∧ l j (i.val.base p) = 1 ∧
    ∀ᶠ x in 𝓝 (i.val.base p), D.w (P.g j) x = l j x • u j x

theorem inverse_unit {l : J → Y → H r → ℂ}
    (hb : ∀ j, Tangent A (U j) (b j)) (hu : Inverse A U b u)
    (hl : ∀ j p, p ∈ U j →
      AnalyticAt ℂ (fun z : H (A.chart p).dim × H r => l j ((A.chart p).e.symm z.1) z.2)
        ((A.chart p).e p,0) ∧ l j p 0 = 1 ∧
      ∀ᶠ z : Y × H r in 𝓝 (p,0), b j z.1 z.2 = l j z.1 z.2 • z.2 ∧ l j z.1 z.2 ≠ 0) :
    P.UnitGerms (P.toAmbient u) (P.evaluate l u) := by
  intro j p hp
  obtain ⟨ha,he,hf⟩ := hl j p hp
  let Q := P.chart j
  have hj := Q.to_tendsto hp
  have hg := patch_identity (hb j) (hu j).1 hp (fun y hy => ((hu j).2 _ hy).mono fun _ h => h.1)
  have hz := (Q.ambient_normalized (hu j).1 p hp).2.1
  have ht : Tendsto (Q.ambientMap (u j)) (𝓝 (show X from i.val.base p)) (𝓝 0) :=
    hz ▸ (Q.ambient_normalized (hu j).1 p hp).1.continuousAt.tendsto
  have ht' := (continuousAt_fst.tendsto.comp hj).prodMk_nhds ht
  refine ⟨P.evaluate_good (hu j).1 hp ha,?_,?_⟩
  · change l j (Q.toProd (i.val.base p)).1 (Q.ambientMap (u j) (i.val.base p)) = 1
    rw [hz,Q.to_zero hp]
    exact he
  filter_upwards [hj.eventually hg,ht'.eventually hf,P.normal j p hp] with x h1 h2 h3
  exact h3.symm.trans (h1.symm.trans h2.1)

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.evaluate_good
#print axioms KT3.CI.Cover.inverse_unit
