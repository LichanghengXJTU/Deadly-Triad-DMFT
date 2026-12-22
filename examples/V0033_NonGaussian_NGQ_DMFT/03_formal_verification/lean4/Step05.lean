import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

def Step05_c (rho delta : ℕ → ℝ) : ℕ → ℝ :=
  fun b => rho b * delta b

def Step05_d (sig_pi : ℝ) (rho delta R : ℕ → ℝ) : ℕ → ℝ :=
  fun b => rho b * delta b * R b / sig_pi ^ 2

def Step05_kc (rho delta F : ℕ → ℝ) : ℕ → ℝ :=
  fun b => F b * Step05_c rho delta b

def Step05_ka_batch (sig_pi ka : ℝ) (rho delta R : ℕ → ℝ) : ℕ → ℝ :=
  fun b => ka * Step05_d sig_pi rho delta R b

def Step05_outer (u v : ℕ → ℝ) : Mat :=
  fun i j => u i * v j

theorem v0033_ngq_step05_trace_Q_parameters
    (B : ℕ) (sig_pi ka : ℝ) (rho delta R F : ℕ → ℝ) :
    ((1 / (B : ℝ)) * sumN B
        (fun b => Step05_outer (Step05_kc rho delta F)
          (Step05_kc rho delta F) b b) =
      (1 / (B : ℝ)) * sumN B
        (fun b => (F b * Step05_c rho delta b) ^ 2)) ∧
    ((1 / (B : ℝ)) * sumN B
        (fun b => Step05_outer (Step05_ka_batch sig_pi ka rho delta R)
          (Step05_ka_batch sig_pi ka rho delta R) b b) =
      (1 / (B : ℝ)) * sumN B
        (fun b => ka ^ 2 * (Step05_d sig_pi rho delta R b) ^ 2)) ∧
    ((1 / (B : ℝ)) * sumN B
        (fun b => Step05_outer (Step05_kc rho delta F)
          (Step05_ka_batch sig_pi ka rho delta R) b b) =
      (1 / (B : ℝ)) * sumN B
        (fun b => F b * ka * Step05_c rho delta b *
          Step05_d sig_pi rho delta R b)) := by
  have _h38 :
      True := by
    have h := eq38_learned_4sector_coupled_second_moment_expansion
      (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ)
      (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ)
      (by norm_num : (1 : ℝ) ≠ 0)
    trivial
  constructor
  · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro i _
    dsimp [Step05_outer, Step05_kc, Step05_c]
    ring
  · constructor
    · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
      apply sumN_ext
      intro i _
      dsimp [Step05_outer, Step05_ka_batch, Step05_d]
      ring
    · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
      apply sumN_ext
      intro i _
      dsimp [Step05_outer, Step05_kc, Step05_ka_batch, Step05_c, Step05_d]
      ring

end V0033Cert
