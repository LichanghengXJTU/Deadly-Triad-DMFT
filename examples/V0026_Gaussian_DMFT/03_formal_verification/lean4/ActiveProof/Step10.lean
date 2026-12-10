import DMFTFoundations

noncomputable section

namespace V0026Cert

open DMFTFoundations

def v0026_B_r (B : ℕ) : ℝ := (B : ℝ)

def v0026_Rmat (D : ℕ) (P A : Mat) : Mat :=
  mat_mul D P (mat_trans A)

def v0026_APA (D : ℕ) (A P : Mat) : Mat :=
  mat_mul D (mat_mul D A P) (mat_trans A)

def v0026_bbT (bbar : Vec) : Mat :=
  mat_outer bbar bbar

def v0026_IpA (A : Mat) : Mat :=
  mat_add mat_id A

def v0026_Deff (D B : ℕ) (A P Q1 : Mat) (bbar : Vec) : Mat :=
  fun r s => (1 / v0026_B_r B) *
    (Q1 r s - v0026_bbT bbar r s - v0026_APA D A P r s)

def v0026_cbar (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) : Vec :=
  fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)

def v0026_cov_second (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec)
    (W0 W1 : ℕ → Mat) (i k : ℕ) : ℝ :=
  sumN S_cnt
    (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k)
      + p1 s * (W1 s i k + mu1 s i * mu1 s k))

def v0026_centered_cov_second (S_cnt : ℕ) (p0 p1 : Vec)
    (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (i k : ℕ) : ℝ :=
  sumN S_cnt
    (fun s =>
      p0 s * (W0 s i k +
        (mu0 s i - v0026_cbar S_cnt p0 p1 mu0 mu1 i) *
        (mu0 s k - v0026_cbar S_cnt p0 p1 mu0 mu1 k))
      + p1 s * (W1 s i k +
        (mu1 s i - v0026_cbar S_cnt p0 p1 mu0 mu1 i) *
        (mu1 s k - v0026_cbar S_cnt p0 p1 mu0 mu1 k)))

theorem v0026_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ) (P A Q1 : Mat) (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    ((P i k
      + v0026_Rmat D P A i k
      + mat_trans (v0026_Rmat D P A) i k
      + (1 / v0026_B_r B) * (Q1 i k - v0026_bbT bbar i k)
      + ((v0026_B_r B - 1) / v0026_B_r B) * v0026_APA D A P i k
      =
      mat_mul D (mat_mul D (v0026_IpA A) P) (mat_trans (v0026_IpA A)) i k
      + v0026_Deff D B A P Q1 bbar i k) ∧
     (B = 1 →
      mat_mul D (mat_mul D (v0026_IpA A) P) (mat_trans (v0026_IpA A)) i k
      + v0026_Deff D B A P Q1 bbar i k
      =
      P i k + v0026_Rmat D P A i k + mat_mul D A P i k
      + Q1 i k - v0026_bbT bbar i k)) ∧
    (v0026_cov_second S_cnt p0 p1 mu0 mu1 W0 W1 i k
      - v0026_cbar S_cnt p0 p1 mu0 mu1 i *
        v0026_cbar S_cnt p0 p1 mu0 mu1 k
      =
      v0026_centered_cov_second S_cnt p0 p1 mu0 mu1 W0 W1 i k) ∧
    ((c_start i + acc_prefix B h_step i) *
        (c_start k + acc_prefix B h_step k)
      =
      c_start i * c_start k + c_start i * acc_prefix B h_step k
      + acc_prefix B h_step i * c_start k
      + sumN B (fun n =>
          acc_prefix n h_step i * h_step n k
          + h_step n i * acc_prefix n h_step k
          + h_step n i * h_step n k)) := by
  constructor
  · unfold v0026_Rmat v0026_APA v0026_bbT v0026_IpA v0026_Deff v0026_B_r
    exact eq30_macroscopic_noise_covariance_evolution_equivalence
        D B P A Q1 bbar i k hB hi hk hsym
  constructor
  · unfold v0026_cov_second v0026_centered_cov_second v0026_cbar
    exact eq34_two_phase_state_conditional_total_covariance
        S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
  · exact eq37_markov_intra_batch_forward_backward_bridge_identity
        B c_start h_step i k

end V0026Cert
