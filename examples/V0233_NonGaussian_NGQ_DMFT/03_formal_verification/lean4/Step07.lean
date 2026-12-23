import DMFTFoundations

noncomputable section

namespace V0233Cert

open DMFTFoundations

theorem v0233_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hproj : ∀ j, j < N →
      inv_sN * sumN S_cnt (fun u => Phi u j * c_w u) = w_vec j) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hR :
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
      = sumN S_cnt (fun u =>
          sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) := by
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    have h1 :
        sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))
        = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j) :=
      sumN_scale_l N (inv_sN * inv_sN) (fun j => Phi s j * Phi u j)
    have h2 :
        (sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))) * c_w u
        = sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) :=
      (sumN_scale_r N (c_w u)
        (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))).symm
    calc
      ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u
          = (sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))) * c_w u :=
              congrArg (fun x : ℝ => x * c_w u) h1.symm
      _ = sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := h2
  have hswap :
      sumN S_cnt (fun u =>
        sumN N (fun j =>
          ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u))
      = sumN N (fun j =>
        sumN S_cnt (fun u =>
          ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) :=
    sumN_comm S_cnt N (fun u j =>
      ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
  have hterm : ∀ j, j < N →
      sumN S_cnt (fun u =>
        ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
      = inv_sN * (w_vec j * Phi s j) := by
    intro j hj
    let B : ℝ := sumN S_cnt (fun u => Phi u j * c_w u)
    have hA : inv_sN * B = w_vec j := hproj j hj
    have hsum :
        sumN S_cnt (fun u =>
          ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
        = (inv_sN * inv_sN * Phi s j) * B := by
      calc
        sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
            = sumN S_cnt (fun u =>
                (inv_sN * inv_sN * Phi s j) * (Phi u j * c_w u)) := by
                apply sumN_ext
                intro u hu
                ring
        _ = (inv_sN * inv_sN * Phi s j) * B :=
                sumN_scale_l S_cnt (inv_sN * inv_sN * Phi s j)
                  (fun u => Phi u j * c_w u)
    calc
      sumN S_cnt (fun u =>
          ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
          = (inv_sN * inv_sN * Phi s j) * B := hsum
      _ = inv_sN * (inv_sN * B) * Phi s j := by ring
      _ = inv_sN * w_vec j * Phi s j := by rw [hA]
      _ = inv_sN * (w_vec j * Phi s j) := by ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (w_vec j * Phi s j)) :=
            (sumN_scale_l N inv_sN (fun j => w_vec j * Phi s j)).symm
    _ = sumN N (fun j =>
          sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) := by
            apply sumN_ext
            intro j hj
            exact (hterm j hj).symm
    _ = sumN S_cnt (fun u =>
          sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) := hswap.symm
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := hR.symm

end V0233Cert
