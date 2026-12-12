import Target

open Matrix

-- On the equator two opposite points have the same lifted imaginary part.
lemma wp_equator (u : ℂ → ℝ) (hu : Continuous u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ u z = u (-z) := by
  have hc : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by simp) _ _
  have h₁ : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have h₂ : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hv : Continuous (fun z : ℂ => u (-z)) := hu.comp continuous_neg
  rcases le_total (u 1) (u (-1)) with h | h
  · obtain ⟨z, hz, he⟩ := hc.intermediate_value₂ h₁ h₂ hu.continuousOn hv.continuousOn
      h (by simpa using h)
    exact ⟨z, by simpa using hz, he⟩
  · obtain ⟨z, hz, he⟩ := hc.intermediate_value₂ h₂ h₁ hu.continuousOn hv.continuousOn
      (by simpa using h) h
    exact ⟨z, by simpa using hz, he⟩

lemma wp_zero (g : ℂ → ℂ) (hg : Continuous g) (ho : ∀ z : ℂ, ‖z‖ = 1 → g (-z) = -g z) :
    ∃ z, g z = 0 := by
  by_contra! hn
  obtain ⟨L, ⟨_, hl⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨g, hg⟩ : C(ℂ, ℂ)) (a₀ := 0) (Complex.exp_log (hn 0)) hn
  have hex (z : ℂ) : Complex.exp (L z) = g z := congrFun hl z
  obtain ⟨z, hz, he⟩ := wp_equator (fun w => (L w).im)
    (Complex.continuous_im.comp L.continuous)
  have h : Complex.exp (L z - L (-z)) = -1 := by
    rw [Complex.exp_sub, hex, hex, ho z hz, div_neg, div_self (hn z)]
  have hr := congrArg Complex.re h
  rw [Complex.exp_re, Complex.sub_im, he, sub_self, Real.cos_zero, mul_one,
    Complex.neg_re, Complex.one_re] at hr
  linarith [Real.exp_pos (L z - L (-z)).re]

-- Stereographic coordinates for the sphere in the paper.
noncomputable def wpDen (z : ℂ) : ℝ := 1 + (z.re ^ 2 + z.im ^ 2)
noncomputable def wpS (z : ℂ) : ℝ := 2 * z.re / wpDen z
noncomputable def wpT (z : ℂ) : ℝ := 2 * z.im / wpDen z
noncomputable def wpD (z : ℂ) : ℝ := (1 - (z.re ^ 2 + z.im ^ 2)) / wpDen z

lemma wp_den_pos (z : ℂ) : 0 < wpDen z := by
  unfold wpDen
  positivity

lemma wp_sphere (z : ℂ) : wpS z ^ 2 + wpT z ^ 2 + wpD z ^ 2 = 1 := by
  unfold wpS wpT wpD
  have h := (wp_den_pos z).ne'
  field_simp
  unfold wpDen
  ring

lemma wp_antipode (z : ℂ) (hz : ‖z‖ = 1) :
    wpS (-z) = -wpS z ∧ wpT (-z) = -wpT z ∧ wpD (-z) = -wpD z := by
  have he : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  simp [wpS, wpT, wpD, wpDen, he, neg_div]

lemma wp_parity (x : Fin 4 → ℝ) : eta *ᵥ x = parity x := by
  funext i
  rw [eta, mulVec_diagonal]
  fin_cases i <;> norm_num [parity]

lemma wp_parity_sq {m : ℕ} (e : Fin m → Fin 4 → ℝ) :
    parityEv (parityEv e) = e := by
  funext i j
  by_cases h : j = 0 <;> simp [parityEv, parity, h]

lemma wp_mdot (x y : Fin 4 → ℝ) : mdot x y = x ⬝ᵥ (eta *ᵥ y) := by
  rw [wp_parity]
  simp [dotProduct, Fin.sum_univ_succ, parity, mdot]
  ring

lemma wp_mdot_map {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * eta * M = eta)
    (x y : Fin 4 → ℝ) : mdot (M *ᵥ x) (M *ᵥ y) = mdot x y := by
  rw [wp_mdot, wp_mdot, ← vecMul_transpose M x, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, hM]

lemma wp_eta_sq : eta * eta = 1 := by
  unfold eta
  rw [diagonal_mul_diagonal]
  have he : ![(1:ℝ), -1, -1, -1] * ![1, -1, -1, -1] = fun _ => 1 := by
    funext i
    fin_cases i <;> norm_num
  exact (congrArg Matrix.diagonal he).trans diagonal_one

lemma wp_eta_det : eta.det = -1 := by
  norm_num [eta, det_diagonal, Fin.prod_univ_succ]

lemma wp_eta_tr : etaᵀ = eta := diagonal_transpose _

lemma wp_eta_pres : etaᵀ * eta * eta = eta := by
  rw [wp_eta_tr, wp_eta_sq, one_mul]

lemma wp_pres_mul {M N : Matrix (Fin 4) (Fin 4) ℝ}
    (hm : Mᵀ * eta * M = eta) (hn : Nᵀ * eta * N = eta) :
    (M * N)ᵀ * eta * (M * N) = eta := by
  rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ,
    ← Matrix.mul_assoc (Mᵀ * eta), hm, ← Matrix.mul_assoc, hn]

lemma wp_pres_tr {M : Matrix (Fin 4) (Fin 4) ℝ} (hm : Mᵀ * eta * M = eta) :
    M * eta * Mᵀ = eta := by
  have hi : (eta * Mᵀ * eta) * M = 1 := by
    rw [Matrix.mul_assoc eta Mᵀ, Matrix.mul_assoc, hm, wp_eta_sq]
  have hj : M * (eta * Mᵀ * eta) = 1 := mul_eq_one_comm.mp hi
  have hk := congrArg (fun N => N * eta) hj
  simpa only [Matrix.mul_assoc, wp_eta_sq, mul_one, one_mul] using hk

lemma wp_unit {M : Matrix (Fin 4) (Fin 4) ℝ} (hm : Mᵀ * eta * M = eta) :
    mdot (Mᵀ 0) (Mᵀ 0) = 1 := by
  rw [wp_mdot, ← Matrix.mul_mul_apply, hm]
  simp [eta]

lemma wp_time_pos (x y : Fin 4 → ℝ) (hx : mdot x x = 1) (hy : mdot y y = 1)
    (px : 0 < x 0) (py : 0 < y 0) : 0 < x ⬝ᵥ y := by
  have h : 0 < 2 * x 0 * y 0 := by positivity
  apply pos_of_mul_pos_right _ h.le
  unfold mdot at hx hy
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 0 < 2 * x 0 * y 0 * (x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + x 3 * y 3)))
  have h1 := congrArg (fun a => a * y 0 ^ 2) hx
  have h2 := congrArg (fun a => a * x 0 ^ 2) hy
  linarith only [h1, h2, sq_pos_of_pos px, sq_pos_of_pos py,
    sq_nonneg (x 1 * y 0 + y 1 * x 0), sq_nonneg (x 2 * y 0 + y 2 * x 0),
    sq_nonneg (x 3 * y 0 + y 3 * x 0)]

lemma wp_so_mul {M N : Matrix (Fin 4) (Fin 4) ℝ} (hm : M ∈ SOplus) (hn : N ∈ SOplus) :
    M * N ∈ SOplus := by
  refine ⟨wp_pres_mul hm.1 hn.1, by rw [det_mul, hm.2.1, hn.2.1, one_mul], ?_⟩
  have ht : Mᵀᵀ * eta * Mᵀ = eta := by rw [transpose_transpose, wp_pres_tr hm.1]
  have hu := wp_unit ht
  rw [transpose_transpose] at hu
  exact wp_time_pos (M 0) (Nᵀ 0) hu (wp_unit hn.1) hm.2.2 hn.2.2

lemma wp_conj {M : Matrix (Fin 4) (Fin 4) ℝ} (h : M ∈ SOplus) :
    eta * M * eta ∈ SOplus := by
  refine ⟨wp_pres_mul (wp_pres_mul wp_eta_pres h.1) wp_eta_pres, ?_, ?_⟩
  · rw [det_mul, det_mul, wp_eta_det, h.2.1]
    norm_num
  · simpa [eta, mul_diagonal, diagonal_mul] using h.2.2

lemma wp_left_inv {M : Matrix (Fin 4) (Fin 4) ℝ} (h : M ∈ SOplus) :
    ∃ N ∈ SOplus, N * M = 1 := by
  have ht : Mᵀ ∈ SOplus := by
    refine ⟨?_, by rw [det_transpose, h.2.1], h.2.2⟩
    rw [transpose_transpose, wp_pres_tr h.1]
  refine ⟨_, wp_conj ht, ?_⟩
  rw [Matrix.mul_assoc eta Mᵀ, Matrix.mul_assoc, h.1, wp_eta_sq]

lemma wp_act_parity (M : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 4))
    (e : Fin 4 → Fin 4 → ℝ) :
    parityEv (act M σ e) = act (eta * M * eta) σ (parityEv e) := by
  funext i
  unfold act parityEv
  rw [← wp_parity, ← wp_parity, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc (eta * M), wp_eta_sq, mul_one]

abbrev WPEvent := Fin 4 → Fin 4 → ℝ

def wpOrbit (e : WPEvent) : Set WPEvent :=
  {v | ∃ M ∈ SOplus, ∃ σ ∈ pairPerms, act M σ e = v}

lemma wp_refl (e : WPEvent) : e ∈ wpOrbit e := by
  refine ⟨1, ⟨by simp, by simp, by simp⟩, Equiv.refl _, fun _ => Iff.rfl, ?_⟩
  funext i
  simp [act]

lemma wp_subset (e : WPEvent) {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ SOplus)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ pairPerms) :
    wpOrbit (act M σ e) ⊆ wpOrbit e := by
  rintro v ⟨N, hN, τ, hτ, rfl⟩
  refine ⟨N * M, wp_so_mul hN hM, τ.trans σ, fun i => (hσ (τ i)).trans (hτ i), ?_⟩
  funext i
  simp [act, mulVec_mulVec]

lemma wp_orbit_act (e : WPEvent) {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ SOplus)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ pairPerms) :
    wpOrbit (act M σ e) = wpOrbit e := by
  refine Set.Subset.antisymm (wp_subset e hM hσ) ?_
  obtain ⟨N, hN, hi⟩ := wp_left_inv hM
  have hs : σ.symm ∈ pairPerms := by
    intro i
    simpa using (hσ (σ.symm i)).symm
  have he : act N σ.symm (act M σ e) = e := by
    funext i
    simp [act, mulVec_mulVec, hi]
  have ht := wp_subset (act M σ e) hN hs
  rwa [he] at ht

-- A linear order distinguishes any two different orbits.
lemma wp_sign {X : Type} :
    ∃ s : X → X → ℝ, (∀ a b, s b a = -s a b) ∧ (∀ a b, a ≠ b → s a b ≠ 0) := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  refine ⟨fun a b => (if a < b then 1 else 0) - (if b < a then 1 else 0), ?_, ?_⟩
  · intro a b
    exact (neg_sub _ _).symm
  · intro a b h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · simp [hlt, hlt.not_gt]
    · simp [hgt, hgt.not_gt]

lemma wp_real (Ω : Set WPEvent) :
    ∃ f : WPEvent → ℝ, invOdd Ω f ∧ ∀ e ∈ Ω, chiralWrt pairPerms e → f e ≠ 0 := by
  obtain ⟨s, hs, hn⟩ := wp_sign (X := Set WPEvent)
  refine ⟨fun e => s (wpOrbit e) (wpOrbit (parityEv e)), ⟨?_, ?_⟩, ?_⟩
  · intro e _ M hM σ hσ
    dsimp only
    rw [wp_orbit_act e hM hσ, wp_act_parity, wp_orbit_act _ (wp_conj hM) hσ]
  · intro e _
    dsimp only
    rw [wp_parity_sq, hs]
  · intro e _ hc
    apply hn
    intro he
    have hp := wp_refl (parityEv e)
    rw [← he] at hp
    obtain ⟨M, hM, σ, hσ, hm⟩ := hp
    exact hc M hM σ hσ hm

noncomputable def wpEvent (s t d : ℝ) : WPEvent :=
  ![![30, 0, 0, 1], ![20, 0, 0, -1],
    ![10 + s, Real.sqrt (4 + t), 0, d], ![10 - s, 0, Real.sqrt (4 - t), -d]]

lemma wp_bounds {s t d : ℝ} (h : s ^ 2 + t ^ 2 + d ^ 2 = 1) :
    -1 ≤ s ∧ s ≤ 1 ∧ -1 ≤ t ∧ t ≤ 1 ∧ d ^ 2 ≤ 1 := by
  have hs : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, sq_nonneg d]
  have ht : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg d]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma wp_coll {s t d : ℝ} (h : s ^ 2 + t ^ 2 + d ^ 2 = 1) :
    wpEvent s t d ∈ collEvents := by
  obtain ⟨hs, hs', ht, ht', hd⟩ := wp_bounds h
  constructor
  · intro i
    fin_cases i
    · norm_num [wpEvent, Vplus, mdot]
    · norm_num [wpEvent, Vplus, mdot]
    · have ha := Real.sq_sqrt (show 0 ≤ 4 + t by linarith)
      norm_num [wpEvent, Vplus, mdot]
      constructor <;> nlinarith [sq_nonneg (s + 1)]
    · have hb := Real.sq_sqrt (show 0 ≤ 4 - t by linarith)
      norm_num [wpEvent, Vplus, mdot]
      constructor <;> nlinarith [sq_nonneg (s - 1)]
  · norm_num [wpEvent, mdot]

lemma wp_gram {M : Matrix (Fin 4) (Fin 4) ℝ} (hm : M ∈ SOplus)
    {σ : Equiv.Perm (Fin 4)} {e : WPEvent} (he : act M σ e = parityEv e) (i j : Fin 4) :
    mdot (e (σ i)) (e (σ j)) = mdot (e i) (e j) := by
  rw [← wp_mdot_map hm.1]
  change mdot (act M σ e i) (act M σ e j) = _
  rw [he]
  unfold parityEv
  rw [← wp_parity, ← wp_parity, wp_mdot_map wp_eta_pres]

lemma wp_span {s t d : ℝ} (h : s ^ 2 + t ^ 2 + d ^ 2 = 1)
    (x : Fin 4 → ℝ) (hx : ∀ j, x ⬝ᵥ wpEvent s t d j = 0) : x = 0 := by
  obtain ⟨_, _, ht, ht', _⟩ := wp_bounds h
  have hp := hx 0
  have hq := hx 1
  norm_num [wpEvent, dotProduct, Fin.sum_univ_succ] at hp hq
  have h0 : x 0 = 0 := by linarith
  have h3 : x 3 = 0 := by linarith
  have ha := hx 2
  have hb := hx 3
  norm_num [wpEvent, dotProduct, Fin.sum_univ_succ, h0, h3] at ha hb
  have h1 : x 1 = 0 := ha.resolve_right (Real.sqrt_pos.2 (by linarith)).ne'
  have h2 : x 2 = 0 := hb.resolve_right (Real.sqrt_pos.2 (by linarith)).ne'
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

lemma wp_fixed {s t d : ℝ} (h : s ^ 2 + t ^ 2 + d ^ 2 = 1)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hm : M ∈ SOplus)
    (he : ∀ j, M *ᵥ wpEvent s t d j = parity (wpEvent s t d j)) : False := by
  have heq : M = eta := by
    apply Matrix.ext
    intro i j
    have hr : M i - eta i = 0 := by
      apply wp_span h
      intro k
      rw [sub_dotProduct, sub_eq_zero]
      change (M *ᵥ wpEvent s t d k) i = (eta *ᵥ wpEvent s t d k) i
      rw [he, wp_parity]
    exact congrFun (sub_eq_zero.mp hr) j
  have hd := hm.2.1
  rw [heq, wp_eta_det] at hd
  norm_num at hd

lemma wp_exchange {s t d : ℝ} (h : s ^ 2 + t ^ 2 + d ^ 2 = 1)
    (hp : mdot (wpEvent s t d 0) (wpEvent s t d 3) =
      mdot (wpEvent s t d 0) (wpEvent s t d 2))
    (hq : mdot (wpEvent s t d 1) (wpEvent s t d 3) =
      mdot (wpEvent s t d 1) (wpEvent s t d 2))
    (ha : mdot (wpEvent s t d 3) (wpEvent s t d 3) =
      mdot (wpEvent s t d 2) (wpEvent s t d 2)) : False := by
  obtain ⟨_, _, ht, ht', _⟩ := wp_bounds h
  norm_num [wpEvent, mdot] at hp hq ha
  have hs : s = 0 := by linarith only [hp, hq]
  have hd : d = 0 := by linarith only [hp, hq]
  have hu : t = 0 := by
    rw [hs, Real.mul_self_sqrt (show 0 ≤ 4 - t by linarith),
      Real.mul_self_sqrt (show 0 ≤ 4 + t by linarith)] at ha
    linarith only [ha]
  norm_num [hs, hd, hu] at h

lemma wp_chiral {s t d : ℝ} (h : s ^ 2 + t ^ 2 + d ^ 2 = 1) :
    chiralWrt pairPerms (wpEvent s t d) := by
  intro M hm σ hσ he
  have hg := wp_gram hm he
  have f0 : σ 0 = 0 := by
    have hp := (hσ 0).mpr (by decide)
    have hc : σ 0 = 0 ∨ σ 0 = 1 := by omega
    rcases hc with hf | hf
    · exact hf
    · have hmass := hg 0 0
      norm_num [hf, wpEvent, mdot] at hmass
  have f1 : σ 1 = 1 := by
    have hq := (hσ 1).mpr (by decide)
    have hne := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
    omega
  have f2 : σ 2 = 2 := by
    have ha : ¬ (σ 2).val < 2 := fun hv => (by decide : ¬ (2 : Fin 4).val < 2) ((hσ 2).mp hv)
    have hc : σ 2 = 2 ∨ σ 2 = 3 := by omega
    rcases hc with hf | hf
    · exact hf
    · exfalso
      apply wp_exchange h
      · simpa only [f0, hf] using hg 0 2
      · simpa only [f1, hf] using hg 1 2
      · simpa only [hf] using hg 2 2
  have f3 : σ 3 = 3 := by
    have hb : ¬ (σ 3).val < 2 := fun hv => (by decide : ¬ (3 : Fin 4).val < 2) ((hσ 3).mp hv)
    have hne := σ.injective.ne (show (3 : Fin 4) ≠ 2 by decide)
    omega
  apply wp_fixed h hm
  intro j
  have hj : σ j = j := by fin_cases j <;> assumption
  simpa only [act, parityEv, hj] using congrFun he j

-- Swapping the two transverse coordinates and applying parity is a rotation.
noncomputable def wpSwap : Equiv.Perm (Fin 4) := Equiv.swap 1 2

noncomputable def wpRot : Matrix (Fin 4) (Fin 4) ℝ := eta * wpSwap.permMatrix ℝ

lemma wp_swap_pres :
    (wpSwap.permMatrix ℝ)ᵀ * eta * wpSwap.permMatrix ℝ = eta := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, transpose_permMatrix, permMatrix_mulVec,
    permMatrix_mulVec, wp_parity, wp_parity]
  funext i
  fin_cases i <;> norm_num [wpSwap, parity, Equiv.swap_apply_def]

lemma wp_rot_vec (x : Fin 4 → ℝ) :
    wpRot *ᵥ x = parity (x ∘ wpSwap) := by
  rw [wpRot, ← mulVec_mulVec, permMatrix_mulVec, wp_parity]

lemma wp_rot_so : wpRot ∈ SOplus := by
  refine ⟨wp_pres_mul wp_eta_pres wp_swap_pres, ?_, ?_⟩
  · rw [wpRot, det_mul, wp_eta_det, det_permutation, wpSwap, Equiv.Perm.sign_swap (by decide)]
    norm_num
  · have hv := congrFun (wp_rot_vec ![1, 0, 0, 0]) 0
    norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wpSwap, parity, Equiv.swap_apply_def] at hv
    rw [hv]
    norm_num

noncomputable def wpAB : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma wp_ab_mem : wpAB ∈ pairPerms := by
  intro i
  fin_cases i <;> decide

lemma wp_rot_act (s t d : ℝ) :
    act wpRot wpAB (wpEvent (-s) (-t) (-d)) = parityEv (wpEvent s t d) := by
  funext i
  unfold act parityEv
  rw [wp_rot_vec]
  apply congrArg parity
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [wpSwap, wpAB, Equiv.swap_apply_def, wpEvent, sub_eq_add_neg]

noncomputable def wpFamily (z : ℂ) := wpEvent (wpS z) (wpT z) (wpD z)

lemma wp_continuous : Continuous wpFamily := by
  have hden : Continuous wpDen := by unfold wpDen; fun_prop
  have hn (z : ℂ) : wpDen z ≠ 0 := (wp_den_pos z).ne'
  have hs : Continuous wpS := by unfold wpS; exact Continuous.div (by fun_prop) hden hn
  have ht : Continuous wpT := by unfold wpT; exact Continuous.div (by fun_prop) hden hn
  have hd : Continuous wpD := by unfold wpD; exact Continuous.div (by fun_prop) hden hn
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [wpFamily, wpEvent] <;> fun_prop

lemma wp_odd {Ω : Set WPEvent} (hΩ : collEvents ⊆ Ω) (f : WPEvent → ℂ)
    (hf : invOdd Ω f) (z : ℂ) (hz : ‖z‖ = 1) :
    f (wpFamily (-z)) = -f (wpFamily z) := by
  have hi := hf.1 (wpFamily (-z)) (hΩ (wp_coll (wp_sphere (-z)))) wpRot wp_rot_so wpAB wp_ab_mem
  rw [← hi, ← hf.2 (wpFamily z) (hΩ (wp_coll (wp_sphere z)))]
  obtain ⟨hs, ht, hd⟩ := wp_antipode z hz
  unfold wpFamily
  rw [hs, ht, hd, wp_rot_act]

lemma wp_result (Ω : Set WPEvent) (hΩ : collEvents ⊆ Ω) : scalarStatement Ω := by
  refine ⟨?_, wp_real Ω⟩
  intro f hc hf
  have hg : Continuous (f ∘ wpFamily) :=
    hc.comp_continuous wp_continuous (fun z => hΩ (wp_coll (wp_sphere z)))
  obtain ⟨z, hz⟩ := wp_zero (f ∘ wpFamily) hg (wp_odd hΩ f hf)
  exact ⟨wpFamily z, hΩ (wp_coll (wp_sphere z)), wp_chiral (wp_sphere z), hz⟩

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨wp_result allEvents (fun _ h => h.1), wp_result collEvents (fun _ h => h)⟩
