import DMFTFoundations

noncomputable section

namespace V0241Cert

open DMFTFoundations

theorem step04_local_blocks
    (D K_dim : ℕ) (L_mat : Mat) (q : Vec)
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    (((-((1 : ℝ) / 2)) *
          sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)) =
        ((-((1 : ℝ) / 2)) *
          quad_form D (mat_mul_gram D K_dim L_mat) q))
    ∧
      (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
          (fun (_ : ℕ) => (0 : ℝ)) X Xhat =
        S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
          (fun (_ : ℕ) => (0 : ℝ)) X Xhat) := by
  refine ⟨?_, ?_⟩
  · exact eq08_gaussian_factor_quadratic_identity D K_dim L_mat q
  · exact eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      (fun (_ : ℕ) => (0 : ℝ)) X Xhat hsym_pp hsym_ss

end V0241Cert

end

namespace V0241Cert
open DMFTFoundations
/- Real Step03 currents are fixed. Each visit slot p has a normalized row
   L p, including repeated states. Each independent standard normal gives
   a log characteristic factor -t²/2. Sum the factors within one role. -/
noncomputable def step04_cfLog (P W Rk : ℕ) (L J : Mat) : ℝ :=
  sumN W (fun i => -(1/2) *
    sumN Rk (fun k => (sumN P (fun p => L p k * J p i))^2))

noncomputable def step04_contract (P W : ℕ) (K J : Mat) : ℝ :=
  sumN P (fun p => sumN P (fun q => K p q * dot W (J p) (J q)))

private theorem step04_role (P W Rk : ℕ) (L J : Mat) :
    step04_cfLog P W Rk L J = -(1/2) * step04_contract P W (mat_mul_gram P Rk L) J := by
  unfold step04_cfLog
  calc
    _ = sumN W (fun i =>
        -(1/2) * quad_form P (mat_mul_gram P Rk L) (fun p => J p i)) := by
      apply sumN_ext
      intro i _
      exact eq08_gaussian_factor_quadratic_identity P Rk L (fun p => J p i)
    _ = _ := by
      rw [sumN_scale_l]
      congr 1
      unfold quad_form step04_contract
      rw [sumN_comm]
      apply sumN_ext
      intro p _
      rw [sumN_comm]
      apply sumN_ext
      intro q _
      unfold dot
      rw [← sumN_scale_l]
      apply sumN_ext
      intro i _
      ring

/- The first two columns of L are deterministic. Keep the measured
   residual Gram for every family. -/
private theorem step04_leading (P Rk p q : ℕ) (L : Mat) (x : Vec)
    (one : ∀ s, L s 0 = 1) (coord : ∀ s, L s 1 = x s) :
    mat_mul_gram P (Rk+2) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (k+2) * L q (k+2)) := by
  unfold mat_mul_gram
  induction Rk with
  | zero => simp [sumN, one, coord]
  | succ k ih =>
    change sumN (k+2) (fun j => L p j * L q j) + L p (k+2) * L q (k+2) =
      1 + x p * x q + (sumN k (fun j => L p (j+2) * L q (j+2)) + L p (k+2) * L q (k+2))
    rw [ih, add_assoc]

theorem v0241_step04_gaussian_bilinear_expansion :
    (∀ (Pphi Ppsi N M A C : ℕ) (Lphi Lpsi Jphi Jpsi : Mat),
      Real.exp (step04_cfLog Pphi N A Lphi Jphi) * Real.exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
      Real.exp (-(1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                          step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) ∧
    (∀ (P Rk p q : ℕ) (L : Mat) (x : Vec),
      (∀ s, L s 0 = 1) → (∀ s, L s 1 = x s) →
      mat_mul_gram P (Rk+2) L p q =
        1 + x p * x q + sumN Rk (fun k => L p (k+2) * L q (k+2))) ∧
    (∀ (D K_dim : ℕ) (L_mat : Mat) (q : Vec)
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      (((-((1 : ℝ) / 2)) *
          sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)) =
        ((-((1 : ℝ) / 2)) *
          quad_form D (mat_mul_gram D K_dim L_mat) q))
    ∧
      (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
          (fun (_ : ℕ) => (0 : ℝ)) X Xhat =
        S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
          (fun (_ : ℕ) => (0 : ℝ)) X Xhat)) := by
  refine ⟨?_, step04_leading, @step04_local_blocks⟩
  intros
  rw [← Real.exp_add, step04_role, step04_role, mul_add]

end V0241Cert
