import DMFTFoundations

noncomputable section
namespace V0238Cert
open DMFTFoundations
set_option maxHeartbeats 1000000

-- Sampling M, critic learned, actor trace. Quantile and Bessel integration on unchanged paths. The two widths are independent.
theorem v0238_ngq_step11_cramer_quenched_and_gram_isometry :
    (∀ (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : ℝ)
    (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q), 0 < F_star → 0 < c_star →
      let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
    let Z_norm    := sumN Q omega_raw
    let w_R_q     := fun q => omega_raw q / Z_norm
    let P1        := span_cov_rect_base S_cnt N inv_N Phi Psi M1
    let P2        := span_cov_rect_base S_cnt N inv_N Phi Psi M2
    let K_L       := gram_from_Phi N inv_N Phi
    let K_R       := gram_from_Phi N inv_N Psi
    (∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1) ∧
    (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
    (frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) ∧
    (∀ (population nodes lo xLo xHi : ℝ),
       let level := max (95 / 100) (1 - Real.log 2 / population);
       let frac := (nodes - 1) * level - lo;
       0 < population → 0 ≤ frac → frac ≤ 1 → xLo ≤ xHi →
       (95 / 100 ≤ level) ∧ (level ≤ 1) ∧
       (xLo + frac * (xHi - xLo) = (1 - frac) * xLo + frac * xHi) ∧
       (xLo ≤ xLo + frac * (xHi - xLo)) ∧ (xLo + frac * (xHi - xLo) ≤ xHi)) ∧
    (∀ (S_cnt : ℕ) (Kphi : Mat) (cw : Vec),
       let quadratic := sumN S_cnt (fun r => sumN S_cnt (fun s => cw r * Kphi r s * cw s));
       let cwNorm := Real.sqrt (max quadratic 0);
       (cwNorm ^ 2 = max quadratic 0) ∧
       (0 ≤ quadratic → cwNorm ^ 2 = quadratic)) ∧
    (∀ (threshold : ℝ), pos_part_R (0 / threshold - 1) = 0) ∧
    (∀ (x t h eps : ℝ),
       0 < x → 0 < eps → 0 < t → 2*t < x → 2*t < eps*x →
       let weight := 1 / (1 + (pos_part_R (x/t - 1))^2 + h^2);
       (0 < weight) ∧ (weight < eps)) ∧
    (∀ (x t : ℝ), 0 ≤ t → 0 ≤ x → x ≤ t → pos_part_R (x/t - 1) = 0) ∧
    (∀ (Q : ℕ) (level : ℝ) (belowF belowC raw_q : Vec),
       let count := sumN Q (fun _ => 1);
       let Z := sumN Q raw_q;
       4 ≤ count → 95/100 ≤ level →
       (count-1)*level < sumN Q belowF → (count-1)*level < sumN Q belowC →
       (∀ q, (q < Q) → belowF q + belowC q - 1 ≤ raw_q q) →
       (∀ q, (q < Q) → 0 ≤ raw_q q) → (∀ q, (q < Q) → raw_q q ≤ 1) →
       (1 < Z) ∧ (0 < 1 - sumN Q (fun q => (raw_q q / Z)^2))) ∧
    (∀ (Q i : ℕ) (raw_q : Vec),
       let Z := sumN Q raw_q;
       let w := fun q => raw_q q / Z;
       (∀ q, (q < Q) → 0 ≤ raw_q q) → (i < Q) → 0 < raw_q i → raw_q i < Z →
       (0 < Z) ∧ (sumN Q w = 1) ∧ (0 < 1 - sumN Q (fun q => (w q)^2))) ∧
    (∀ (Q : ℕ) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q);
       let ybar := sumN Q (fun q => w q * y q);
       let denom := 1 - sumN Q (fun q => (w q)^2);
       let moment := sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) / denom;
       sumN Q w = 1 → 0 < denom →
       (moment * denom = sumN Q (fun q => w q * x q * y q) - xbar * ybar) ∧
       (moment = sumN Q (fun q => w q * (y q - ybar) * (x q - xbar)) / denom)) ∧
    (∀ (Q : ℕ) (w x : Vec) (offset : ℝ), sumN Q w = 1 →
       sumN Q (fun q => w q * (offset + x q)) = offset + sumN Q (fun q => w q * x q)) ∧
    (∀ (Q D : ℕ) (w a : Vec) (z : Mat),
       sumN Q (fun q => w q * sumN D (fun i => a i * z q i)) =
       sumN D (fun i => a i * sumN Q (fun q => w q * z q i))) ∧
    (∀ (Q D : ℕ) (w a b : Vec) (centered : Mat),
       let denom := 1 - sumN Q (fun q => (w q)^2);
       let covAB := fun i j => sumN Q (fun q => w q * centered q i * centered q j) / denom;
       let dotA := fun q => sumN D (fun i => a i * centered q i);
       let dotB := fun q => sumN D (fun j => b j * centered q j);
       sumN Q (fun q => w q * (dotA q * dotB q)) / denom =
       sumN D (fun i => sumN D (fun j => a i * covAB i j * b j))) ∧
    (∀ (S_cnt N M : ℕ) (Phi Psi M1 M2 : Mat),
       let P := fun (C : Mat) i j => sumN S_cnt (fun t => Psi t j * sumN S_cnt (fun s => Phi s i * C s t));
       let gramLeft := fun s u => sumN N (fun i => Phi s i * Phi u i);
       let gramRight := fun t v => sumN M (fun j => Psi t j * Psi v j);
       sumN N (fun i => sumN M (fun j => P M1 i j * P M2 i j)) =
       sumN S_cnt (fun t => sumN S_cnt (fun v =>
         gramRight t v * sumN S_cnt (fun s => sumN S_cnt (fun u => gramLeft s u * M1 s t * M2 u v))))) ∧
    (∀ (Q : ℕ) (w centerX centerY : Vec) (width : ℝ),
       let denom := 1 - sumN Q (fun q => (w q)^2);
       0 ≤ width →
       width * (sumN Q (fun q => w q * centerX q * centerY q) / denom) =
       sumN Q (fun q => w q * (Real.sqrt width * centerX q) * (Real.sqrt width * centerY q)) / denom) ∧
    (∀ (p m gap residual : ℝ),
       let h := 2*m^2 - p^2;
       0 < p → 0 < m → 0 < h →
       (-(residual^2)/p^2 + (residual-gap)^2/(2*m^2) =
       -(h/(2*m^2*p^2))*(residual+p^2*gap/h)^2 + gap^2/h)) ∧
    (∀ (p m gamma : ℝ),
       let h := 2*m^2 - p^2;
       0 < p → 0 < m → 0 < h →
       (gamma^2*m/p^2) * (m*p/Real.sqrt h) =
       gamma^2*m^2/(p*Real.sqrt h)) ∧
    (∀ (p m gap logRatio : ℝ),
       let h := 2*m^2 - p^2;
       let slope := m^2-p^2;
       let lambda2 := 2*logRatio - Real.log (h/p^2)/2 + gap^2/h;
       let v2 := logRatio - slope/(2*h) + gap^2*(3*h-2*slope)/(2*h^2);
       0 < h →
       2*v2-lambda2 = Real.log (h/p^2)/2 - slope/h + 2*m^2*gap^2/h^2) ∧
    (∀ (population rate n B : ℝ), 0 < rate →
       (n * B ≤ Real.log population / rate ↔ n * B * rate ≤ Real.log population)) ∧
    (∀ (population rate n B : ℝ), 0 < rate → 0 < B → 1 ≤ n →
       Real.log population / rate < B → Real.log population / rate < n * B) ∧
    (∀ (Q : ℕ) (wOld wNew z zNew : Vec),
       sumN Q (fun q => wNew q * zNew q) - sumN Q (fun q => wOld q * z q) =
       sumN Q (fun q => wOld q * (zNew q - z q)) +
       sumN Q (fun q => (wNew q - wOld q) * zNew q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 hQ2 _ _
    exact eq48_quenched_quantile_damping_bessel_and_rect_gram Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 hQ2
  · intro population nodes lo xLo xHi level frac hp hl hh h
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_, by ring, ?_, ?_⟩
    · exact sub_le_self _ (div_nonneg (Real.log_nonneg (by norm_num)) hp.le)
    · nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h)]
  · intro S_cnt Kphi cw quadratic cwNorm
    have hq : cwNorm ^ 2 = max quadratic 0 := Real.sq_sqrt (le_max_right _ _)
    exact ⟨hq,fun h => hq.trans (max_eq_left h)⟩
  · intro threshold
    unfold pos_part_R
    rw [zero_div]
    exact max_eq_right (by norm_num)
  · intro x t h eps hx he ht h1 h2 weight
    have hh : pos_part_R (x/t - 1) = x/t - 1 := max_eq_left (sub_nonneg.mpr ((le_div_iff₀ ht).mpr (by linarith)))
    have hden : 0 < 1 + (pos_part_R (x/t - 1))^2 + h^2 := by positivity
    refine ⟨one_div_pos.mpr hden, (div_lt_iff₀ hden).mpr ?_⟩
    rw [hh]
    have h3 : 4*t^2 < eps*x^2 := by nlinarith [mul_lt_mul_of_pos_right h1 ht, mul_lt_mul_of_pos_right h2 hx]
    have h4 : x^2 ≤ 4*(x-t)^2 := by nlinarith [mul_nonneg (show 0 ≤ x-2*t by linarith) (show 0 ≤ 3*x-2*t by linarith)]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg t)
    have identity : eps * (1 + (x/t - 1)^2 + h^2) * t^2 = eps * (t^2 + (x-t)^2 + (h*t)^2) := by field_simp <;> ring_nf <;> simp
    rw [identity]
    nlinarith [mul_le_mul_of_nonneg_left h4 he.le, mul_nonneg he.le (sq_nonneg t), mul_nonneg he.le (sq_nonneg (h*t))]
  · intro x t ht hx h
    apply max_eq_right
    rcases ht.eq_or_lt with rfl | hpos
    · simp
    · exact sub_nonpos.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  · intro Q level belowF belowC raw_q count Z hc hl hf hk hb hp hu
    have lower : 0 ≤ sumN Q (fun q => raw_q q - (belowF q + belowC q - 1)) :=
      sumN_nonneg _ _ (fun q hq => sub_nonneg.mpr (hb q hq))
    rw [sumN_minus, sumN_minus, sumN_plus] at lower
    have hz : 1 < Z := by
      change 0 ≤ Z - (sumN Q belowF + sumN Q belowC - count) at lower
      nlinarith
    have hpos : 0 < Z := by linarith
    have upper : 0 ≤ sumN Q (fun q => raw_q q - (raw_q q)^2) := by
      apply sumN_nonneg; intro q hq; nlinarith [hp q hq, hu q hq]
    rw [sumN_minus] at upper
    change 0 ≤ Z - sumN Q (fun q => (raw_q q)^2) at upper
    have heq : sumN Q (fun q => (raw_q q / Z)^2) = sumN Q (fun q => (raw_q q)^2) / Z^2 := by
      simp only [div_pow]
      simp only [div_eq_mul_inv,sumN_scale_r]
    rw [heq]
    exact ⟨hz,sub_pos.mpr ((div_lt_one (sq_pos_of_pos hpos)).mpr (by nlinarith))⟩
  · intro Q i raw_q Z w hp hi hri hri'
    have hz : 0 < Z := hri.trans hri'
    have hs : sumN Q w = 1 := by
      change sumN Q (fun q => raw_q q / Z) = 1
      simp only [div_eq_mul_inv, sumN_scale_r]
      exact mul_inv_cancel₀ hz.ne'
    have leSum : ∀ f : Vec, (∀ q, q < Q → 0 ≤ f q) → ∀ r, r < Q → f r ≤ sumN Q f := by
      intro f hf r hr
      rw [sumN_eq_finset_sum]
      exact Finset.single_le_sum (f := f) (fun q hq => hf q (Finset.mem_range.mp hq)) (Finset.mem_range.mpr hr)
    have hn : ∀ q, q < Q → 0 ≤ w q := fun q hq => div_nonneg (hp q hq) hz.le
    have hb : ∀ q, q < Q → 0 ≤ w q - (w q)^2 := by
      intro q hq
      have hq1 := leSum w hn q hq
      rw [hs] at hq1
      nlinarith [hn q hq]
    have hi0 : 0 < w i := div_pos hri hz
    have hi1 : w i < 1 := (div_lt_one hz).mpr hri'
    have hl := leSum _ hb i hi
    rw [sumN_minus,hs] at hl
    exact ⟨hz,hs,by nlinarith⟩
  · intro Q w x y xbar ybar denom moment hs hd
    constructor
    · change (_ / denom) * denom = _
      rw [div_mul_cancel₀ _ hd.ne']
      calc
        _ = sumN Q (fun q => w q * x q * y q) - sumN Q (fun q => ybar * (w q * x q)) - sumN Q (fun q => xbar * (w q * y q)) + sumN Q (fun q => (xbar * ybar) * w q) := by
          rw [← sumN_minus, ← sumN_minus, ← sumN_plus]
          apply sumN_ext; intros; ring
        _ = _ := by rw [sumN_scale_l, sumN_scale_l, sumN_scale_l, hs]; dsimp [xbar, ybar]; ring
    · dsimp [moment]
      apply congrArg (fun t => t / denom)
      apply sumN_ext; intros; ring
  · intro Q w x offset hs
    calc
      _ = offset * sumN Q w + sumN Q (fun q => w q * x q) := by
        rw [← sumN_scale_l, ← sumN_plus]; apply sumN_ext; intros; ring
      _ = _ := by rw [hs]; ring
  · intro Q D w a z
    calc
      _ = sumN Q (fun q => sumN D (fun i => w q * (a i * z q i))) := by
        apply sumN_ext; intros; rw [sumN_scale_l]
      _ = _ := by
        rw [sumN_comm]; apply sumN_ext; intro i _
        rw [← sumN_scale_l]; apply sumN_ext; intros; ring
  · intro Q D w a b centered denom covAB dotA dotB
    calc
      _ = sumN Q (fun q => sumN D (fun i => sumN D (fun j =>
                 w q * (a i * centered q i * (b j * centered q j)) * denom⁻¹))) := by
        rw [div_eq_mul_inv, ← sumN_scale_r]
        apply sumN_ext; intro q _
        dsimp [dotA,dotB]
        rw [sumN_mul_prod, ← sumN_scale_l, ← sumN_scale_r]
        apply sumN_ext; intro i _
        rw [sumN_scale_r, ← sumN_scale_l]
      _ = _ := by
        rw [sumN_comm]; apply sumN_ext; intro i _
        rw [sumN_comm]; apply sumN_ext; intro j _
        dsimp [covAB]
        rw [div_eq_mul_inv, ← sumN_scale_r, ← sumN_scale_l, ← sumN_scale_r]
        apply sumN_ext; intro q _; ring
  · intro S_cnt N M Phi Psi M1 M2 P gramLeft gramRight
    have proj : ∀ (D : ℕ) (A : Mat) (x y : Vec),
        sumN D (fun j => sumN S_cnt (fun t => A t j * x t) * sumN S_cnt (fun v => A v j * y v)) =
        sumN S_cnt (fun t => sumN S_cnt (fun v => sumN D (fun j => A t j * A v j) * x t * y v)) := by
      intro D A x y
      calc
        _ = sumN D (fun j => sumN S_cnt (fun t => sumN S_cnt (fun v => A t j * x t * (A v j * y v)))) := by
          apply sumN_ext; intro j _; rw [sumN_mul_prod]
        _ = _ := by
          rw [sumN_comm]
          apply sumN_ext; intro t _; rw [sumN_comm]
          apply sumN_ext; intro v _; rw [← sumN_scale_r, ← sumN_scale_r]
          apply sumN_ext; intro j _; ring
    calc
      _ = sumN N (fun i => sumN S_cnt (fun t => sumN S_cnt (fun v => gramRight t v *
                 sumN S_cnt (fun s => Phi s i * M1 s t) * sumN S_cnt (fun u => Phi u i * M2 u v)))) := by
        apply sumN_ext; intro i _
        exact proj M Psi (fun t => sumN S_cnt (fun s => Phi s i * M1 s t)) (fun v => sumN S_cnt (fun u => Phi u i * M2 u v))
      _ = _ := by
        rw [sumN_comm]
        apply sumN_ext; intro t _; rw [sumN_comm]
        apply sumN_ext; intro v _
        have hr := proj N Phi (fun s => M1 s t) (fun u => M2 u v)
        dsimp [gramLeft]
        rw [← hr, ← sumN_scale_l]
        apply sumN_ext; intro i _; ring
  · intro Q w centerX centerY width denom hw
    rw [← mul_div_assoc, ← sumN_scale_l]
    apply congrArg (fun t => t / denom)
    apply sumN_ext; intro q _
    calc
      _ = (Real.sqrt width)^2 * (w q * centerX q * centerY q) := by rw [Real.sq_sqrt hw]
      _ = _ := by ring
  · intro p m gap residual h hp hm hh
    field_simp
    dsimp [h]
    ring
  · intro p m gamma h hp hm hh
    have hr := Real.sqrt_pos.2 hh
    field_simp <;> ring
  · intro p m gap logRatio h slope lambda2 v2 hh
    dsimp [v2,lambda2]
    field_simp
    dsimp [h,slope]
    ring
  · intro population rate n B hr; exact le_div_iff₀ hr
  · intros; nlinarith
  · intros
    rw [← sumN_minus, ← sumN_plus]
    apply sumN_ext; intros; ring
end V0238Cert
