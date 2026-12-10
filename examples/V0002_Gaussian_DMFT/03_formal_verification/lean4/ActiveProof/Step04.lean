import DMFTFoundations

noncomputable section
namespace V0002Cert
open DMFTFoundations

private theorem sumN_sq_expand (n : ℕ) (f : ℕ → ℝ) :
    (sumN n f) ^ 2 = sumN n (fun i => sumN n (fun j => f i * f j)) := by
  have hsucc : ∀ (m : ℕ) (g : ℕ → ℝ), sumN (m + 1) g = sumN m g + g m := by
    intro m g
    simp [sumN, add_comm, add_left_comm, add_assoc]
  induction n with
  | zero =>
      simp [sumN]
  | succ n ih =>
      rw [hsucc n f]
      rw [hsucc n (fun i => sumN (n + 1) (fun j => f i * f j))]
      have hinner : ∀ i, sumN (n + 1) (fun j => f i * f j) =
          sumN n (fun j => f i * f j) + f i * f n := by
        intro i
        rw [hsucc n (fun j => f i * f j)]
      have h1 : sumN n (fun i => sumN (n + 1) (fun j => f i * f j)) =
          sumN n (fun i => sumN n (fun j => f i * f j) + f i * f n) := by
        apply sumN_ext
        intro i hi
        exact hinner i
      rw [h1]
      rw [sumN_plus]
      rw [hsucc n (fun j => f n * f j)]
      rw [← ih]
      rw [sumN_scale_r]
      rw [sumN_scale_l]
      ring

private theorem gaussian_quadratic_factor
    (D Kdim : ℕ) (L_mat : Mat) (q : Vec) :
    -(1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = -(1 / 2) * blin D D (fun i j => sumN Kdim (fun k => L_mat i k * L_mat j k)) q q := by
  unfold blin
  have hmain :
      sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
        = sumN D (fun i => sumN D (fun j =>
            q i * (sumN Kdim (fun k => L_mat i k * L_mat j k)) * q j)) := by
    calc
      sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
          = sumN Kdim (fun k => sumN D (fun i => sumN D (fun j =>
              (L_mat i k * q i) * (L_mat j k * q j)))) := by
            apply sumN_ext
            intro k hk
            exact sumN_sq_expand D (fun i => L_mat i k * q i)
      _ = sumN D (fun i => sumN Kdim (fun k => sumN D (fun j =>
              (L_mat i k * q i) * (L_mat j k * q j)))) := by
            rw [sumN_comm]
      _ = sumN D (fun i => sumN D (fun j => sumN Kdim (fun k =>
              (L_mat i k * q i) * (L_mat j k * q j)))) := by
            apply sumN_ext
            intro i hi
            rw [sumN_comm]
      _ = sumN D (fun i => sumN D (fun j =>
              q i * (sumN Kdim (fun k => L_mat i k * L_mat j k)) * q j)) := by
            apply sumN_ext
            intro i hi
            apply sumN_ext
            intro j hj
            calc
              sumN Kdim (fun k => (L_mat i k * q i) * (L_mat j k * q j))
                  = sumN Kdim (fun k => (q i * (L_mat i k * L_mat j k)) * q j) := by
                    apply sumN_ext
                    intro k hk
                    ring
              _ = (sumN Kdim (fun k => q i * (L_mat i k * L_mat j k))) * q j := by
                    rw [sumN_scale_r]
              _ = (q i * sumN Kdim (fun k => L_mat i k * L_mat j k)) * q j := by
                    rw [sumN_scale_l]
  exact congrArg (fun x : ℝ => -(1 / 2) * x) hmain

theorem v0002_step04_gaussian_bilinear_expansion
    (N M D Kdim : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3) (L_mat : Mat) (q : Vec)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    ( (-(1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2),
        S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) =
      ( -(1 / 2) * blin D D (fun i j => sumN Kdim (fun k => L_mat i k * L_mat j k)) q q,
        S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) ) := by
  exact Prod.ext
    (gaussian_quadratic_factor D Kdim L_mat q)
    (eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat hsym_pp hsym_ss)

end V0002Cert
