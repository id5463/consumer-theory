import ConsumerTheory.Basic

/-!
# Duality between Utility Maximization (UMP) and Expenditure Minimization (EMP)

This file proves the core duality theorems connecting Walrasian demand / indirect utility
and Hicksian demand / expenditure minimization (Mas-Colell–Whinston–Green, Propositions 3.E.1–3.E.3):
1. `hicksian_of_walrasian` (UMP ⇒ EMP): under local nonsatiation, every Walrasian demand at `(p, w)`
   is a Hicksian demand at `(p, u x)` with minimal expenditure `w`.
2. `walrasian_of_hicksian` (EMP ⇒ UMP): under continuity of `u`, convexity of `X`, and a cheaper
   point `x₀ ∈ X` (`p · x₀ < w`), every Hicksian demand at `(p, u₀)` with cost `w` is a Walrasian
   demand at `(p, w)` attaining utility `u₀`.
3. `hicksian_utility_eq`: under the cheaper-point condition, a Hicksian demand attains `u h = u₀`
   with equality.
4. `expenditure_indirectUtility` (`e(p, v(p, w)) = w`) and
   `indirectUtility_expenditure` (`v(p, e(p, u₀)) = u₀`).
-/

namespace ConsumerTheory

/-- **UMP ⇒ EMP**: under local nonsatiation, any Walrasian demand `x` at `(p, w)` solves the
expenditure minimization problem at `(p, u x)` with minimal expenditure `w`. -/
theorem hicksian_of_walrasian {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hlns : LocallyNonsatiated u X) {p : Fin n → ℝ} {w : ℝ} {x : Fin n → ℝ}
    (hx : IsWalrasianDemand u X p w x) :
    IsHicksianDemand u X p (u x) x := by
  have hwal : dot p x = w := walras_law hlns hx
  refine ⟨hx.1, le_refl (u x), ?_⟩
  intro y hyX hyu
  by_contra hlt
  push Not at hlt
  rw [hwal] at hlt
  have hcont : ContinuousAt (fun z => dot p z) y := (continuous_dot_right p).continuousAt
  have hopen : ∀ᶠ z in nhds y, dot p z < w := hcont.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hopen
  obtain ⟨ε, hε_pos, hε⟩ := hopen
  obtain ⟨z, hzX, hz_dist, hz_u⟩ := hlns y hyX ε hε_pos
  have hz_budget : dot p z ≤ w := (hε (by simpa [dist_eq_norm] using hz_dist)).le
  linarith [hx.2.2 z hzX hz_budget]

private lemma exists_cheaper_above {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hX : Convex ℝ X) (hu : ContinuousOn u X)
    {p y x₀ : Fin n → ℝ} {u₀ w : ℝ}
    (hyX : y ∈ X) (hx₀X : x₀ ∈ X)
    (hy_budget : dot p y ≤ w) (hx₀_lt : dot p x₀ < w)
    (hy_u : u₀ < u y) :
    ∃ z ∈ X, u₀ ≤ u z ∧ dot p z < w := by
  let γ : ℝ → Fin n → ℝ := fun t => (1 - t) • y + t • x₀
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ X := fun t ht =>
    hX hyX hx₀X (by linarith [ht.2]) ht.1 (by ring)
  have hu_comp : ContinuousWithinAt (u ∘ γ) (Set.Icc (0 : ℝ) 1) 0 := by
    have h1 : ContinuousWithinAt u X (γ 0) := by rw [hγ0]; exact hu y hyX
    exact h1.comp hγ_cont.continuousWithinAt hγ_mem
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1), u₀ < u (γ t) := by
    have h0 : u₀ < (u ∘ γ) 0 := by simpa [hγ0] using hy_u
    exact hu_comp.eventually (lt_mem_nhds h0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_le1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le1⟩
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  refine ⟨γ t, hγ_mem t ht_mem, (hδ ht_dist ht_mem).le, ?_⟩
  have hdot : dot p (γ t) = (1 - t) * dot p y + t * dot p x₀ := by
    simp [γ, dot_add_right, dot_smul_right]
  rw [hdot]
  nlinarith

/-- **EMP ⇒ UMP**: if `X` is convex, `u` is continuous on `X`, `h` solves EMP at `(p, u₀)` with
expenditure `w = p · h`, and there exists a strictly cheaper bundle `x₀ ∈ X` (`p · x₀ < w`),
then `h` solves UMP at `(p, w)`. -/
theorem walrasian_of_hicksian {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hX : Convex ℝ X) (hu : ContinuousOn u X)
    {p : Fin n → ℝ} {u₀ : ℝ} {h : Fin n → ℝ}
    (hh : IsHicksianDemand u X p u₀ h)
    (hcheap : ∃ x₀ ∈ X, dot p x₀ < dot p h) :
    IsWalrasianDemand u X p (dot p h) h := by
  obtain ⟨x₀, hx₀X, hx₀_lt⟩ := hcheap
  refine ⟨hh.1, le_refl _, ?_⟩
  intro y hyX hy_budget
  by_contra hgt
  push Not at hgt
  have hy_gt_u0 : u₀ < u y := lt_of_le_of_lt hh.2.1 hgt
  obtain ⟨z, hzX, hzu, hz_lt⟩ :=
    exists_cheaper_above hX hu hyX hx₀X hy_budget hx₀_lt hy_gt_u0
  linarith [hh.2.2 z hzX hzu]

/-- Under convexity, continuity, and a cheaper point, every Hicksian demand achieves the target
utility with equality: `u h = u₀`. -/
theorem hicksian_utility_eq {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hX : Convex ℝ X) (hu : ContinuousOn u X)
    {p : Fin n → ℝ} {u₀ : ℝ} {h : Fin n → ℝ}
    (hh : IsHicksianDemand u X p u₀ h)
    (hcheap : ∃ x₀ ∈ X, dot p x₀ < dot p h) :
    u h = u₀ := by
  obtain ⟨x₀, hx₀X, hx₀_lt⟩ := hcheap
  by_contra hne
  have hgt : u₀ < u h := lt_of_le_of_ne hh.2.1 (Ne.symm hne)
  obtain ⟨z, hzX, hzu, hz_lt⟩ :=
    exists_cheaper_above hX hu hh.1 hx₀X (le_refl _) hx₀_lt hgt
  linarith [hh.2.2 z hzX hzu]

/-- **Duality Identity I (`e(p, v(p, w)) = w`)**: under local nonsatiation, the minimal
expenditure required to reach the indirect utility `u x` of a Walrasian demand at `(p, w)` equals `w`. -/
theorem expenditure_indirectUtility {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hlns : LocallyNonsatiated u X) {p : Fin n → ℝ} {w : ℝ} {x h : Fin n → ℝ}
    (hx : IsWalrasianDemand u X p w x)
    (hh : IsHicksianDemand u X p (u x) h) :
    dot p h = w := by
  have hx_hicks : IsHicksianDemand u X p (u x) x := hicksian_of_walrasian hlns hx
  have h1 : dot p h ≤ dot p x := hh.2.2 x hx_hicks.1 hx_hicks.2.1
  have h2 : dot p x ≤ dot p h := hx_hicks.2.2 h hh.1 hh.2.1
  have hwal : dot p x = w := walras_law hlns hx
  linarith

/-- **Duality Identity II (`v(p, e(p, u₀)) = u₀`)**: under convexity, continuity, and a cheaper
point, the indirect utility at wealth `e(p, u₀) = p · h` equals `u₀`. -/
theorem indirectUtility_expenditure {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hX : Convex ℝ X) (hu : ContinuousOn u X)
    {p : Fin n → ℝ} {u₀ : ℝ} {h x : Fin n → ℝ}
    (hh : IsHicksianDemand u X p u₀ h)
    (hcheap : ∃ x₀ ∈ X, dot p x₀ < dot p h)
    (hx : IsWalrasianDemand u X p (dot p h) x) :
    u x = u₀ := by
  have hh_wal : IsWalrasianDemand u X p (dot p h) h := walrasian_of_hicksian hX hu hh hcheap
  have h1 : u x ≤ u h := hh_wal.2.2 x hx.1 hx.2.1
  have h2 : u h ≤ u x := hx.2.2 h hh_wal.1 hh_wal.2.1
  have hu0 : u h = u₀ := hicksian_utility_eq hX hu hh hcheap
  linarith

end ConsumerTheory
