import DMFTFoundations

noncomputable section

namespace V0099Cert

open DMFTFoundations

theorem v0099_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (hinv : inv_sN ≠ 0)
    (hs : s < S_cnt)
    (Phi : Mat) (w_vec c_w : Vec)
    (hrec : ∀ j, j < N →
      sumN S_cnt (fun u => Phi u j * c_w u) = w_vec j / inv_sN) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  unfold gram_from_Phi
  have hstep1 :
      sumN S_cnt
          (fun u =>
            (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi u j)) * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt
              (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u))) := by
    have hinner :
        ∀ u, u < S_cnt →
          (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi u j)) * c_w u
            = (inv_sN * inv_sN) *
                sumN N (fun j => Phi s j * (Phi u j * c_w u)) := by
      intro u hu
      have hprod :
          sumN N (fun j => Phi s j * (Phi u j * c_w u))
            = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
        apply sumN_ext
        intro j hj
        ring
      rw [hprod]
      rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
      ring
    calc
      sumN S_cnt
          (fun u =>
            (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi u j)) * c_w u)
          = sumN S_cnt
              (fun u =>
                (inv_sN * inv_sN) *
                  sumN N (fun j => Phi s j * (Phi u j * c_w u))) := by
            apply sumN_ext
            intro u hu
            exact hinner u hu
      _ = (inv_sN * inv_sN) *
            sumN S_cnt
              (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u))) := by
            rw [sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u)))]
  have hcomm :
      sumN S_cnt
          (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u)))
        = sumN N
            (fun j => sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u))) := by
    exact sumN_comm S_cnt N (fun u j => Phi s j * (Phi u j * c_w u))
  have hpull :
      sumN N
          (fun j => sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u)))
        = sumN N
            (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
    apply sumN_ext
    intro j hj
    rw [sumN_scale_l S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
  have hrecsum :
      sumN N
          (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
        = sumN N (fun j => Phi s j * (w_vec j / inv_sN)) := by
    apply sumN_ext
    intro j hj
    rw [hrec j hj]
  have hfinal_sum :
      sumN N (fun j => Phi s j * (w_vec j / inv_sN))
        = sumN N (fun j => w_vec j * Phi s j) * inv_sN⁻¹ := by
    have h1 :
        sumN N (fun j => Phi s j * (w_vec j / inv_sN))
          = sumN N (fun j => (w_vec j * Phi s j) * inv_sN⁻¹) := by
      apply sumN_ext
      intro j hj
      rw [div_eq_mul_inv]
      ring
    rw [h1]
    rw [sumN_scale_r N inv_sN⁻¹ (fun j => w_vec j * Phi s j)]
  have hcancel : (inv_sN * inv_sN) * inv_sN⁻¹ = inv_sN := by
    rw [mul_assoc, mul_inv_cancel₀ hinv, mul_one]
  have hmain :
      sumN S_cnt
          (fun u =>
            (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi u j)) * c_w u)
        = inv_sN * sumN N (fun j => w_vec j * Phi s j) := by
    calc
      sumN S_cnt
          (fun u =>
            (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi u j)) * c_w u)
          = (inv_sN * inv_sN) *
              sumN S_cnt
                (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u))) := hstep1
      _ = (inv_sN * inv_sN) *
            sumN N
              (fun j => sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u))) := by
            rw [hcomm]
      _ = (inv_sN * inv_sN) *
            sumN N
              (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
            rw [hpull]
      _ = (inv_sN * inv_sN) *
            sumN N (fun j => Phi s j * (w_vec j / inv_sN)) := by
            rw [hrecsum]
      _ = (inv_sN * inv_sN) *
            (sumN N (fun j => w_vec j * Phi s j) * inv_sN⁻¹) := by
            rw [hfinal_sum]
      _ = ((inv_sN * inv_sN) * inv_sN⁻¹) *
            sumN N (fun j => w_vec j * Phi s j) := by
            ring
      _ = inv_sN * sumN N (fun j => w_vec j * Phi s j) := by
            rw [hcancel]
  exact hmain.symm

end V0099Cert

end
