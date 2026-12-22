import DMFTFoundations

noncomputable section

namespace V0124Cert

open DMFTFoundations

theorem v0124_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN sqrt_N : ℝ)
    (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (h_scale : inv_sN * sqrt_N = 1)
    (hGram :
      sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
        = sqrt_N * sumN N (fun j => w_vec j * Phi s j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hinner1 (u : ℕ) :
      (sumN N (fun j => Phi s j * Phi u j)) * c_w u
        = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
    exact (sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)).symm
  have hscaled :
      sumN S_cnt (fun u => (inv_sN * inv_sN) *
          ((sumN N (fun j => Phi s j * Phi u j)) * c_w u))
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    exact sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
  have hinnerSum :
      sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro u hu
    exact hinner1 u
  have hswap :
      sumN S_cnt (fun u =>
          sumN N (fun j => (Phi s j * Phi u j) * c_w u))
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    exact sumN_comm S_cnt N (fun u j => (Phi s j * Phi u j) * c_w u)
  have hinner2 (j : ℕ) :
      sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)
        = Phi s j * sumN S_cnt (fun u => Phi u j * c_w u) := by
    calc
      sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)
          = sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u)) := by
              apply sumN_ext
              intro u hu
              ring
      _ = Phi s j * sumN S_cnt (fun u => Phi u j * c_w u) := by
              exact sumN_scale_l S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)
  have hinnerN :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
        = sumN N (fun j =>
            Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
    apply sumN_ext
    intro j hj
    exact hinner2 j
  have hcoef : (inv_sN * inv_sN) * sqrt_N = inv_sN := by
    calc
      (inv_sN * inv_sN) * sqrt_N = inv_sN * (inv_sN * sqrt_N) := by ring
      _ = inv_sN * 1 := by rw [h_scale]
      _ = inv_sN := by ring
  have hgram_eq :
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    calc
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u => (inv_sN * inv_sN) *
              ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
              apply sumN_ext
              intro u hu
              unfold gram_from_Phi
              ring
      _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := hscaled
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = ((inv_sN * inv_sN) * sqrt_N) *
            sumN N (fun j => w_vec j * Phi s j) := by
            have hL : inv_sN = (inv_sN * inv_sN) * sqrt_N := hcoef.symm
            exact congrArg (fun c => c * sumN N (fun j => w_vec j * Phi s j)) hL
    _ = (inv_sN * inv_sN) *
          (sqrt_N * sumN N (fun j => w_vec j * Phi s j)) := by ring
    _ = (inv_sN * inv_sN) *
          sumN N (fun j =>
            Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
            rw [← hGram]
    _ = (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
            rw [← hinnerN]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
            rw [← hswap]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
            rw [← hinnerSum]
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            rw [← hgram_eq]

end V0124Cert
