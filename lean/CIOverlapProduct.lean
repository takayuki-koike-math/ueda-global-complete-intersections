import CIProduct
import CIOverlap

/-! # Product charts retain the chosen common local section coordinates -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {e : Y → X} {U V : Opens Y} {n m r : ℕ} {p : Y}

open ANNS.ChapterII ANNS.ChapterII.Ringed
namespace Product
variable {i : A.object ⟶ AX.object} {T : Opens X} {w : X → H r}
    (D : Product i n r p T w) {y : Y} [T2Space Y]

def patch : Patch A AX (show Y → X from i.val.base) D.box.baseOpen n r where
  c := D.c
  d := D.d
  split := Slice.blocks n r
  ambient := D.ambient
  axis := D.axis
  trace _ hp := D.trace hp

theorem normal (hp : y ∈ D.box.baseOpen) :
    ∀ᶠ x in 𝓝 (i.val.base y), (D.patch.toProd x).2 = w x := by
  filter_upwards [D.c.open_source.eventually_mem (D.trace hp).1] with x hx
  exact D.last x hx

theorem on_fiber (hp : y ∈ D.box.baseOpen) :
    ∀ᶠ q in 𝓝 (y,(0 : Fin r → ℂ)), w (D.patch.fromProd q) = q.2 := by
  filter_upwards [(D.patch.from_tendsto hp).eventually (D.normal hp),
    D.patch.to_from hp] with q h₁ h₂
  exact h₁.symm.trans (congrArg Prod.snd h₂)

theorem inside (hp : y ∈ D.box.baseOpen) : i.val.base y ∈ T := D.sub (D.trace hp).1

end Product
end
end KT3.CI
#print axioms KT3.CI.Product.normal
#print axioms KT3.CI.Product.on_fiber
#print axioms KT3.CI.Product.inside
