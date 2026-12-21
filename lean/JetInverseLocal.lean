import JetInverseGraph
import CorrectionRoot
import ANNS.ChapterIII.AtlasFunctions

/-! # Finite polynomial inversion with holomorphic parameters on the ambient atlas -/
namespace KT3.JetInverse
open ANNS.ChapterIII.ComplexGeometry KT3.Laurent Filter
open scoped Topology Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X : Type} [TopologicalSpace X] {AX : Atlas X} {p : X}
    {s : X → ℂ} {a : ℕ → X → ℂ} {m : ℕ}

def root (s : X → ℂ) (a : ℕ → X → ℂ) (m : ℕ) (x : X) :=
  selectedRoot (fun v => v + (∑ l ∈ Finset.Icc 1 m, a l x * v^(l+1)) = s x)

theorem on_atlas (hs : AX.Good s p) (hs₀ : s p = 0)
    (ha : ∀ l ∈ Finset.Icc 1 m, AX.Good (a l) p) :
    AX.Good (root s a m) p ∧ root s a m p = 0 ∧
      ∀ᶠ z in 𝓝 (p,(0 : ℂ)),
        z.2 + (∑ l ∈ Finset.Icc 1 m, a l z.1 * z.2 ^ (l+1)) = s z.1 ↔ root s a m z.1 = z.2 := by
  let c := (AX.chart p).e
  have hp : p ∈ c.source := AX.mem p
  have hw : AnalyticAt ℂ (s ∘ c.symm) (c p) := hs
  have h0 : (s ∘ c.symm) (c p) = 0 := by rw [Function.comp_apply,c.left_inv hp,hs₀]
  have hcoeff (l : ℕ) (hl : l ∈ Finset.Icc 1 m) :
      AnalyticAt ℂ (a l ∘ c.symm) (c p) := ha l hl
  obtain ⟨u,hu,hz,ht⟩ := polynomial (a := fun l => a l ∘ c.symm) hw h0 hcoeff
  have he : u =ᶠ[𝓝 (c p)] root s a m ∘ c.symm :=
    eventually_selectedRoot (e := fun x v => v +
      (∑ l ∈ Finset.Icc 1 m, a l (c.symm x) * v^(l+1)) = s (c.symm x)) hu.continuousAt hz ht
  have hgood : AX.Good (root s a m) p := hu.congr he
  have hv := he.eq_of_nhds.symm.trans hz
  rw [Function.comp_apply,c.left_inv hp] at hv
  refine ⟨hgood,hv,?_⟩
  have hfst : Tendsto (@Prod.fst X ℂ) (𝓝 (p,(0 : ℂ))) (𝓝 p) :=
    continuous_fst.continuousAt
  have hsnd : Tendsto (@Prod.snd X ℂ) (𝓝 (p,(0 : ℂ))) (𝓝 0) :=
    continuous_snd.continuousAt
  have hc := (c.continuousAt hp).tendsto.comp hfst
  have hprod := hc.prodMk_nhds hsnd
  filter_upwards [hprod.eventually ht,hc.eventually he,hfst.eventually
    (c.eventually_left_inverse hp)] with z h h' hx
  change z.2 + (∑ l ∈ Finset.Icc 1 m, a l (c.symm (c z.1)) * z.2 ^ (l+1)) =
    s (c.symm (c z.1)) ↔ u (c z.1) = z.2 at h
  change u (c z.1) = root s a m (c.symm (c z.1)) at h'
  rwa [h',hx] at h

theorem on_graph (hs : AX.Good s p) (hs₀ : s p = 0)
    (ha : ∀ l ∈ Finset.Icc 1 m, AX.Good (a l) p)
    {u : X → ℂ} (hu : AX.Good u p) (hu₀ : u p = 0) :
    ∀ᶠ x in 𝓝 p, u x + (∑ l ∈ Finset.Icc 1 m, a l x * u x ^ (l+1)) = s x ↔
      root s a m x = u x := by
  have hc : Tendsto (fun x => (x,u x)) (𝓝 p) (𝓝 (p,(0 : ℂ))) := by
    simpa only [hu₀,id_eq] using (tendsto_id.prodMk_nhds hu.continuousAt.tendsto)
  exact hc.eventually (on_atlas hs hs₀ ha).2.2

end
end KT3.JetInverse

#print axioms KT3.JetInverse.on_atlas
#print axioms KT3.JetInverse.on_graph
