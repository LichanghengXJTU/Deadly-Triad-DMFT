import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

def step06_ybar (B : ℕ) (y : ℕ → ℕ → Vec) (a : ℕ) : Vec :=
  fun j => (1 / (B : ℝ)) * sumN B (fun b => y a b j)

def step06_mOfP (P : Param4) (a : ℕ) : Vec :=
  if a = 0 then P.p4_w
  else if a = 1 then P.p4_pi
  else if a = 2 then P.p4_mu
  else P.p4_aux

def step06_lambda (B : ℕ) (y : ℕ → ℕ → Vec) (m : ℕ → Vec) (a : ℕ) : Vec :=
  fun j => step06_ybar B y a j - m a j

def step06_pair (N B : ℕ) (lam : ℕ → Vec) : ℝ :=
  -(((B : ℝ) / 2) * sumN 4 (fun a => dot N (lam a) (lam a)))

def step06_AC (N B : ℕ) (lam m : ℕ → Vec) : ℝ :=
  -((B : ℝ) * sumN 4 (fun a => dot N (lam a) (m a)))

def step06_traj (N : ℕ) (ell : ℕ → ℝ) (y : ℕ → ℕ → Vec)
    (lam : ℕ → Vec) (b : ℕ) : ℝ :=
  ell b + sumN 4 (fun a => dot N (lam a) (y a b))

def step06_GA (N : ℕ) (ell : ℕ → ℝ) (lam : ℕ → Vec) (b : ℕ) : ℝ :=
  ell b + (1 / 2) * sumN 4 (fun a => dot N (lam a) (lam a))

theorem v0263_ngq_step06_weighted_macro_split
    (N B : ℕ) (hB : 0 < B) (P : Param4)
    (y : ℕ → ℕ → Vec) (ell : ℕ → ℝ) :
    step06_pair N B (step06_lambda B y (step06_mOfP P)) +
      step06_AC N B (step06_lambda B y (step06_mOfP P)) (step06_mOfP P) +
      sumN B (fun b => step06_traj N ell y (step06_lambda B y (step06_mOfP P)) b) =
    sumN B (fun b => step06_GA N ell (step06_lambda B y (step06_mOfP P)) b) := by
  let ZV : Vec := fun _ => 0
  let ZM : Mat := fun _ _ => 0
  let KB0 : KernelBlocks := ⟨ZM, ZM, ZM, ZM, ZM, ZM⟩
  let X0 : Param3 := ⟨ZV, ZV, ZV⟩
  let OP0 : CollectiveOP :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let L0 : ConjugateOP :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let zf : ℕ → ℝ := fun _ => 0
  let h12 := eq12_macro_action_three_part_split
    N 0 B KB0 0 0 0 0 0 0 ZV X0 X0 zf zf zf zf zf OP0 L0 hB

  let m : ℕ → Vec := step06_mOfP P
  let lam : ℕ → Vec := step06_lambda B y m
  change step06_pair N B lam +
      step06_AC N B lam m +
      sumN B (fun b => step06_traj N ell y lam b) =
    sumN B (fun b => step06_GA N ell lam b)

  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos

  have hsum_const (n : ℕ) (c : ℝ) :
      sumN n (fun _ => c) = (n : ℝ) * c := by
    induction n with
    | zero =>
        simp [sumN]
    | succ n ih =>
        simp [sumN, ih, Nat.cast_add, Nat.cast_one] <;> ring

  have hsum_y (a j : ℕ) :
      sumN B (fun b => y a b j) = (B : ℝ) * step06_ybar B y a j := by
    dsimp only [step06_ybar]
    rw [one_div]
    symm
    calc
      (B : ℝ) * ((B : ℝ)⁻¹ * sumN B (fun b => y a b j))
          = ((B : ℝ) * (B : ℝ)⁻¹) * sumN B (fun b => y a b j) := by
              rw [mul_assoc]
      _ = (1 : ℝ) * sumN B (fun b => y a b j) := by
              rw [mul_inv_cancel₀ hBne]
      _ = sumN B (fun b => y a b j) := by
              rw [one_mul]

  have hsum_dot_y (a : ℕ) :
      sumN B (fun b => dot N (lam a) (y a b)) =
        (B : ℝ) * dot N (lam a) (step06_ybar B y a) := by
    unfold dot
    rw [sumN_comm B N (fun b j => lam a j * y a b j)]
    have hcoord : ∀ j,
        sumN B (fun b => lam a j * y a b j) =
          (B : ℝ) * (lam a j * step06_ybar B y a j) := by
      intro j
      rw [sumN_scale_l B (lam a j) (fun b => y a b j)]
      rw [hsum_y a j]
      ring
    calc
      sumN N (fun j => sumN B (fun b => lam a j * y a b j))
          = sumN N (fun j => (B : ℝ) * (lam a j * step06_ybar B y a j)) := by
              apply sumN_ext
              intro j _
              exact hcoord j
      _ = (B : ℝ) * sumN N (fun j => lam a j * step06_ybar B y a j) := by
              rw [sumN_scale_l]

  have hybar_eq (a : ℕ) :
      step06_ybar B y a = fun j => lam a j + m a j := by
    funext j
    dsimp only [lam, step06_lambda]
    ring

  have hdot_add (a : ℕ) :
      dot N (lam a) (step06_ybar B y a) =
        dot N (lam a) (lam a) + dot N (lam a) (m a) := by
    rw [hybar_eq a]
    exact dot_add_r N (lam a) (lam a) (m a)

  let SLL : ℝ := sumN 4 (fun a => dot N (lam a) (lam a))
  let SLM : ℝ := sumN 4 (fun a => dot N (lam a) (m a))

  have h_traj_sectors :
      sumN B (fun b => sumN 4 (fun a => dot N (lam a) (y a b))) =
        (B : ℝ) * (SLL + SLM) := by
    rw [sumN_comm B 4 (fun b a => dot N (lam a) (y a b))]
    have h1 :
        sumN 4 (fun a => sumN B (fun b => dot N (lam a) (y a b))) =
          sumN 4 (fun a =>
            (B : ℝ) * dot N (lam a) (step06_ybar B y a)) := by
      apply sumN_ext
      intro a _
      exact hsum_dot_y a
    rw [h1]
    rw [sumN_scale_l]
    have h2 :
        sumN 4 (fun a => dot N (lam a) (step06_ybar B y a)) = SLL + SLM := by
      calc
        sumN 4 (fun a => dot N (lam a) (step06_ybar B y a))
            = sumN 4 (fun a =>
                dot N (lam a) (lam a) + dot N (lam a) (m a)) := by
                apply sumN_ext
                intro a _
                exact hdot_add a
        _ = sumN 4 (fun a => dot N (lam a) (lam a)) +
              sumN 4 (fun a => dot N (lam a) (m a)) := by
                rw [sumN_plus]
        _ = SLL + SLM := rfl
    rw [h2]

  have h_traj_sum :
      sumN B (fun b => step06_traj N ell y lam b) =
        sumN B ell + (B : ℝ) * (SLL + SLM) := by
    dsimp only [step06_traj]
    rw [sumN_plus]
    rw [h_traj_sectors]

  have h_LHS :
      step06_pair N B lam + step06_AC N B lam m +
          sumN B (fun b => step06_traj N ell y lam b) =
        sumN B ell + ((B : ℝ) / 2) * SLL := by
    rw [h_traj_sum]
    dsimp only [step06_pair, step06_AC]
    ring

  have h_RHS :
      sumN B (fun b => step06_GA N ell lam b) =
        sumN B ell + ((B : ℝ) / 2) * SLL := by
    dsimp only [step06_GA]
    rw [sumN_plus]
    rw [hsum_const B ((1 / 2) * SLL)]
    ring

  exact h_LHS.trans h_RHS.symm

end V0263Cert
