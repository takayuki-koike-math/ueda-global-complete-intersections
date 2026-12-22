import DPKPSurface
import DPTProduct

/-! # §2.1. Independence at degree one and cancellation in every degree -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent Down.Bertini
open CurveIndex Cartier Cartier.Twist

variable {T : Stage}

theorem independent_third (s : Fin 3 → sec T.L.sheaf ⊤) (hc : Complete s) :
    ∀ c d : ℂ, s 2 ≠ T.A.object.scalar c • s 0 + T.A.object.scalar d • s 1 := by
  intro c d he
  let v : H 3 := ![c,d,0]
  let w : H 3 := ![0,0,1]
  have hv : s 2 = ∑ j, T.A.object.scalar (v j) • s j := by
    simpa [Fin.sum_univ_succ,v] using he
  have hw : s 2 = ∑ j, T.A.object.scalar (w j) • s j := by
    simp [Fin.sum_univ_succ,w]
  exact zero_ne_one (congrFun ((hc (s 2)).unique hv hw) 2 : (0 : ℂ) = 1)

variable {r : ℕ}

private theorem independent_second (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (z : ℂ) : s 1 ≠ T.A.object.scalar z • s 0 := by
  intro he
  have single (i : Fin (r+2)) (w : ℂ) :
      (∑ j, T.A.object.scalar ((Pi.single i w : H (r+2)) j) • s j) =
        T.A.object.scalar w • s i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Pi.single_eq_same]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero,zero_smul]
  have h₀ : s 1 = ∑ j, T.A.object.scalar ((Pi.single 0 z : H (r+2)) j) • s j :=
    he.trans (single 0 z).symm
  have h₁ : s 1 = ∑ j, T.A.object.scalar ((Pi.single 1 1 : H (r+2)) j) • s j := by
    rw [single,map_one,one_smul]
  have h := congrFun ((hc (s 1)).unique h₀ h₁) 1
  rw [Pi.single_eq_of_ne (by simp : (1 : Fin (r+2)) ≠ 0),Pi.single_eq_same] at h
  exact zero_ne_one h

variable [CompactSpace T.X] [ConnectedSpace T.X]

private theorem cancel_constants (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (u v : Rk T 0) (he : times (s 0) 0 v = times (s 1) 0 u) : u = 0 := by
  obtain ⟨a,ha⟩ := (encode_zero_range T (encode T 0 u)).mp ⟨u,rfl⟩
  obtain ⟨d,hd⟩ := (encode_zero_range T (encode T 0 v)).mp ⟨v,rfl⟩
  by_cases hz : a = 0
  · apply encode_injective T 0
    rw [ha,hz,map_zero]
    rfl
  have e := congrArg (encode T (0+1)) he
  rw [encode_times,encode_times,ha,hd] at e
  apply False.elim
  apply independent_second s hc (d/a)
  apply coordSec_proportional
  funext x
  have h := congrFun e x
  change coordSec (s 0) x * d = coordSec (s 1) x * a at h
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hz]
  exact h.symm.trans (mul_comm _ _)

variable [T2Space T.X] [SecondCountableTopology T.X]

/-- In degree zero the two coefficients are constants. In positive degree
the local equations are relatively prime by the degree-one calculation. -/
theorem second_all (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m)) (hd : Degree.top (S := T) b = 1)
    (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s) :
    ∀ k, ∀ u : Rk T k, times (s 1) k u ∈ part s 1 (k+1) → u ∈ part s 1 k := by
  have h₁ (k : ℕ) : part s 1 (k+1) = LinearMap.range (times (s 0) k) := by
    have hh := part_step s 0 k
    rw [Fin.val_zero,part_zero,bot_sup_eq] at hh
    exact hh
  intro k u hu
  rw [h₁] at hu
  obtain ⟨v,hv⟩ := hu
  cases k with
  | zero =>
    rw [cancel_constants s hc u v hv]
    exact (part s 1 0).zero_mem
  | succ k =>
    rw [h₁]
    let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
    have hn (j : Fin (r+2)) : s j ≠ 0 := by
      let a : H (r+2) := fun i => if i = j then 1 else 0
      have hz : a ≠ 0 := fun e => by simpa [a] using congrFun e j
      simpa [a,ite_smul] using hc.nonzero hz
    obtain ⟨c⟩ := (Framing.frames_iff (M := T.L.sheaf)).mpr T.L.rank
    have he (j : Fin (r+2)) :
        pic (Section.divisor (R := T.A.object) c (s j) T.A.manifold (hn j)) = Line.cl T.L :=
      Section.picard (R := T.A.object) c (s j) T.A.manifold (hn j) T.L.rank
    obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
    exact coprime_cancel (s 0) (s 1) (hn 0) c
      (pair_coprime (R := T.A.object) T.A.manifold c (s 0) (s 1) (hn 0) (hn 1)
        (distinct_divisors s hc c (hn 0) (hn 1))
        (fundamental_unsplit b g hg hd _ (he 0))
        (fun E hE h₀ => effective_trivial (T := T) E hE h₀)
        ((he 0).trans (he 1).symm)) k u v hv.symm

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.independent_third
#print axioms KT3.CI.DP.Hilbert.second_all
