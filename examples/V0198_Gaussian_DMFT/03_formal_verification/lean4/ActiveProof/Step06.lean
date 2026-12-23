import DMFTFoundations
noncomputable section
namespace V0198Cert
open DMFTFoundations

abbrev Step06_Arr := ℕ → ℕ → Vec

structure Step06_OP where
  H : Step06_Arr
  U : Step06_Arr
  Q : Step06_Arr

structure Step06_Lambda where
  LH : Step06_Arr
  LU : Step06_Arr
  LQ : Step06_Arr

def Step06_ipArr (N M : ℕ) (L A : Step06_Arr) : ℝ :=
  sumN N (fun n => sumN M (fun m => dot 16 (A n m) (L n m)))

def Step06_ip (N M : ℕ) (L : Step06_Lambda) (O : Step06_OP) : ℝ :=
  Step06_ipArr N M L.LH O.H + Step06_ipArr N M L.LU O.U + Step06_ipArr N M L.LQ O.Q

def Step06_subOP (A B : Step06_OP) : Step06_OP where
  H := fun n m j => A.H n m j - B.H n m j
  U := fun n m j => A.U n m j - B.U n m j
  Q := fun n m j => A.Q n m j - B.Q n m j

def Step06_sumOP (count : ℕ) (Os : ℕ → Step06_OP) : Step06_OP where
  H := fun n m j => sumN count (fun b => (Os b).H n m j)
  U := fun n m j => sumN count (fun b => (Os b).U n m j)
  Q := fun n m j => sumN count (fun b => (Os b).Q n m j)

theorem v0198_step06_macro_action_three_part_split
    (N M B : ℕ)
    (O OAC : Step06_OP)
    (Lam Phi : Step06_Lambda)
    (Ob : ℕ → Step06_OP)
    (S0 : ℕ → ℝ)
    (hclos : OAC = Step06_sumOP B Ob) :
    Step06_ip N M Lam O +
      Step06_ip N M Lam (Step06_subOP OAC O) +
      sumN B (fun b => S0 b + Step06_ip N M Phi (Ob b) - Step06_ip N M Lam (Ob b))
    =
    sumN B (fun b => S0 b + Step06_ip N M Phi (Ob b)) := by
  have ipArr_sub :
      ∀ (L A A' : Step06_Arr),
        Step06_ipArr N M L (fun n m j => A n m j - A' n m j)
          = Step06_ipArr N M L A - Step06_ipArr N M L A' := by
    intro L A A'
    unfold Step06_ipArr
    calc
      sumN N (fun n => sumN M (fun m => dot 16 (fun j => A n m j - A' n m j) (L n m)))
        = sumN N (fun n => sumN M (fun m =>
            dot 16 (A n m) (L n m) - dot 16 (A' n m) (L n m))) := by
          apply sumN_ext
          intro n hn
          apply sumN_ext
          intro m hm
          exact dot_sub_l 16 (A n m) (A' n m) (L n m)
      _ = sumN N (fun n =>
            sumN M (fun m => dot 16 (A n m) (L n m)) -
            sumN M (fun m => dot 16 (A' n m) (L n m))) := by
          apply sumN_ext
          intro n hn
          exact sumN_minus M
            (fun m => dot 16 (A n m) (L n m))
            (fun m => dot 16 (A' n m) (L n m))
      _ = sumN N (fun n => sumN M (fun m => dot 16 (A n m) (L n m))) -
          sumN N (fun n => sumN M (fun m => dot 16 (A' n m) (L n m))) := by
          exact sumN_minus N
            (fun n => sumN M (fun m => dot 16 (A n m) (L n m)))
            (fun n => sumN M (fun m => dot 16 (A' n m) (L n m)))

  have ip_sub :
      ∀ (L : Step06_Lambda) (A A' : Step06_OP),
        Step06_ip N M L (Step06_subOP A A') =
          Step06_ip N M L A - Step06_ip N M L A' := by
    intro L A A'
    change
      Step06_ipArr N M L.LH (fun n m j => A.H n m j - A'.H n m j) +
      Step06_ipArr N M L.LU (fun n m j => A.U n m j - A'.U n m j) +
      Step06_ipArr N M L.LQ (fun n m j => A.Q n m j - A'.Q n m j)
      =
      (Step06_ipArr N M L.LH A.H + Step06_ipArr N M L.LU A.U + Step06_ipArr N M L.LQ A.Q) -
      (Step06_ipArr N M L.LH A'.H + Step06_ipArr N M L.LU A'.U + Step06_ipArr N M L.LQ A'.Q)
    rw [ipArr_sub L.LH A.H A'.H,
        ipArr_sub L.LU A.U A'.U,
        ipArr_sub L.LQ A.Q A'.Q]
    ring

  have ipArr_sum :
      ∀ (L : Step06_Arr) (count : ℕ) (As : ℕ → Step06_Arr),
        Step06_ipArr N M L (fun n m j => sumN count (fun b => As b n m j))
          = sumN count (fun b => Step06_ipArr N M L (As b)) := by
    intro L count As
    unfold Step06_ipArr dot
    change
      sumN N (fun n => sumN M (fun m => sumN 16 (fun j =>
        (sumN count (fun b => As b n m j)) * L n m j)))
      =
      sumN count (fun b => sumN N (fun n => sumN M (fun m => sumN 16 (fun j =>
        As b n m j * L n m j))))
    calc
      sumN N (fun n => sumN M (fun m => sumN 16 (fun j =>
        (sumN count (fun b => As b n m j)) * L n m j)))
        = sumN N (fun n => sumN M (fun m => sumN 16 (fun j =>
            sumN count (fun b => As b n m j * L n m j)))) := by
          apply sumN_ext
          intro n hn
          apply sumN_ext
          intro m hm
          apply sumN_ext
          intro j hj
          rw [← sumN_scale_r count (L n m j) (fun b => As b n m j)]
      _ = sumN N (fun n => sumN M (fun m => sumN count (fun b =>
            sumN 16 (fun j => As b n m j * L n m j)))) := by
          apply sumN_ext
          intro n hn
          apply sumN_ext
          intro m hm
          exact sumN_comm 16 count (fun j b => As b n m j * L n m j)
      _ = sumN N (fun n => sumN count (fun b => sumN M (fun m =>
            sumN 16 (fun j => As b n m j * L n m j)))) := by
          apply sumN_ext
          intro n hn
          exact sumN_comm M count
            (fun m b => sumN 16 (fun j => As b n m j * L n m j))
      _ = sumN count (fun b => sumN N (fun n => sumN M (fun m =>
            sumN 16 (fun j => As b n m j * L n m j)))) := by
          exact sumN_comm N count
            (fun n b => sumN M (fun m => sumN 16 (fun j => As b n m j * L n m j)))

  have ip_sum :
      ∀ (L : Step06_Lambda) (count : ℕ) (Os : ℕ → Step06_OP),
        Step06_ip N M L (Step06_sumOP count Os)
          = sumN count (fun b => Step06_ip N M L (Os b)) := by
    intro L count Os
    change
      Step06_ipArr N M L.LH (fun n m j => sumN count (fun b => (Os b).H n m j)) +
      Step06_ipArr N M L.LU (fun n m j => sumN count (fun b => (Os b).U n m j)) +
      Step06_ipArr N M L.LQ (fun n m j => sumN count (fun b => (Os b).Q n m j))
      =
      sumN count (fun b =>
        Step06_ipArr N M L.LH (Os b).H +
        Step06_ipArr N M L.LU (Os b).U +
        Step06_ipArr N M L.LQ (Os b).Q)
    calc
      Step06_ipArr N M L.LH (fun n m j => sumN count (fun b => (Os b).H n m j)) +
        Step06_ipArr N M L.LU (fun n m j => sumN count (fun b => (Os b).U n m j)) +
        Step06_ipArr N M L.LQ (fun n m j => sumN count (fun b => (Os b).Q n m j))
        = sumN count (fun b => Step06_ipArr N M L.LH (Os b).H) +
          sumN count (fun b => Step06_ipArr N M L.LU (Os b).U) +
          sumN count (fun b => Step06_ipArr N M L.LQ (Os b).Q) := by
          rw [ipArr_sum L.LH count (fun b => (Os b).H),
              ipArr_sum L.LU count (fun b => (Os b).U),
              ipArr_sum L.LQ count (fun b => (Os b).Q)]
      _ = sumN count (fun b =>
            Step06_ipArr N M L.LH (Os b).H +
            Step06_ipArr N M L.LU (Os b).U +
            Step06_ipArr N M L.LQ (Os b).Q) := by
          rw [← sumN_plus count
                (fun b => Step06_ipArr N M L.LH (Os b).H)
                (fun b => Step06_ipArr N M L.LU (Os b).U)]
          rw [← sumN_plus count
                (fun b =>
                  Step06_ipArr N M L.LH (Os b).H +
                  Step06_ipArr N M L.LU (Os b).U)
                (fun b => Step06_ipArr N M L.LQ (Os b).Q)]

  have h_sub :
      Step06_ip N M Lam (Step06_subOP OAC O)
        = Step06_ip N M Lam OAC - Step06_ip N M Lam O :=
    ip_sub Lam OAC O

  have h_phi_sum :
      sumN B (fun b => Step06_ip N M Phi (Ob b))
        = Step06_ip N M Phi (Step06_sumOP B Ob) :=
    (ip_sum Phi B Ob).symm

  have h_lam_sum :
      sumN B (fun b => Step06_ip N M Lam (Ob b))
        = Step06_ip N M Lam (Step06_sumOP B Ob) :=
    (ip_sum Lam B Ob).symm

  have h_traj_sum :
      sumN B (fun b => S0 b + Step06_ip N M Phi (Ob b) - Step06_ip N M Lam (Ob b))
        = sumN B (fun b => S0 b + Step06_ip N M Phi (Ob b)) -
          sumN B (fun b => Step06_ip N M Lam (Ob b)) :=
    sumN_minus B
      (fun b => S0 b + Step06_ip N M Phi (Ob b))
      (fun b => Step06_ip N M Lam (Ob b))

  have h_ga_sum :
      sumN B (fun b => S0 b + Step06_ip N M Phi (Ob b))
        = sumN B S0 + Step06_ip N M Phi (Step06_sumOP B Ob) := by
    rw [sumN_plus B S0 (fun b => Step06_ip N M Phi (Ob b))]
    rw [h_phi_sum]

  have hOAC :
      Step06_ip N M Lam OAC
        = Step06_ip N M Lam (Step06_sumOP B Ob) := by
    rw [hclos]

  rw [h_sub, h_traj_sum, h_ga_sum, h_lam_sum, hOAC]
  ring

end V0198Cert
end
