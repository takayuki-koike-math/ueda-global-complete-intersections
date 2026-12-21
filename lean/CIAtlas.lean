import CILineEdges
import CIOverlapAnalytic

/-! # Product charts for a common family of sections -/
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
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}

structure Cover (D : LineAtlas i r) (n : ℕ) (U : J → Opens Y) where
  g : J → Y
  sub : ∀ j p, p ∈ U j → i.val.base p ∈ D.G (g j)
  chart : ∀ j, Patch A AX (show Y → X from i.val.base) (U j) n r
  normal : ∀ j p, p ∈ U j → ∀ᶠ x in 𝓝 (i.val.base p), ((chart j).toProd x).2 = D.w (g j) x

namespace Cover
variable (P : Cover D n U)

abbrev N := D.edges P.g P.sub

theorem read (hj : p ∈ U j) (hk : p ∈ U k) :
    transition P.N j k p = D.t (P.g j) (P.g k) p := D.read P.g P.sub hj hk

theorem on_fiber (hj : p ∈ U j) :
    ∀ᶠ q in 𝓝 (p,(0 : Fin r → ℂ)), D.w (P.g j) ((P.chart j).fromProd q) = q.2 := by
  filter_upwards [((P.chart j).from_tendsto hj).eventually (P.normal j p hj),
    (P.chart j).to_from hj] with q h₁ h₂
  exact h₁.symm.trans (congrArg Prod.snd h₂)

def swap (j k : J) (q : Y × (Fin r → ℂ)) := (P.chart k).toProd ((P.chart j).fromProd q)

theorem swap_zero (hj : p ∈ U j) (hk : p ∈ U k) : P.swap j k (p,0) = (p,0) := by
  rw [swap,(P.chart j).from_zero hj,(P.chart k).to_zero hk]

theorem swap_comp (hj : p ∈ U j) (hk : p ∈ U k) (l : J) :
    ∀ᶠ q in 𝓝 (p,(0 : Fin r → ℂ)), P.swap k l (P.swap j k q) = P.swap j l q := by
  filter_upwards [((P.chart j).from_tendsto hj).eventually ((P.chart k).from_to hk)] with q hq
  unfold swap
  rw [hq]

theorem normal_swap (hj : p ∈ U j) (hk : p ∈ U k) :
    ∀ᶠ q in 𝓝 (p,(0 : Fin r → ℂ)),
      (P.swap j k q).2 = D.factor (P.g k) (P.g j) ((P.chart j).fromProd q) • q.2 := by
  have ht := (P.chart j).from_tendsto hj
  filter_upwards [P.on_fiber hj,ht.eventually (P.normal k p hk),
    ht.eventually ((D.G _).isOpen.eventually_mem (P.sub j p hj)),
    ht.eventually ((D.G _).isOpen.eventually_mem (P.sub k p hk))] with q he hn ha hb
  rw [swap,hn,D.change hb ha,he]
end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.read
#print axioms KT3.CI.Cover.on_fiber
#print axioms KT3.CI.Cover.swap_zero
#print axioms KT3.CI.Cover.swap_comp
#print axioms KT3.CI.Cover.normal_swap
