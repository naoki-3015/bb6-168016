Require Import List Arith Lia.
Require Import Grind39h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE71 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen71.py).   *)
Lemma E71ssaX : 224257712448 = 1048576 * 213868 + 860480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71ssaX : 860480 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71ssaX : 224257712448 / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71ssaX E71ssaX). Qed.
Lemma M71ssaX : 224257712448 mod 1048576 = 860480.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71ssaX E71ssaX). Qed.
Lemma E71ssaY : 224257712446 = 1048576 * 213868 + 860478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71ssaY : 860478 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71ssaY : 224257712446 / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71ssaY E71ssaY). Qed.
Lemma M71ssaY : 224257712446 mod 1048576 = 860478.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71ssaY E71ssaY). Qed.
Lemma E71ssa : 860478 + 2 = 860480.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM71ssa : 224257712448 = S (S 224257712446).
Proof.
  rewrite <- (ADD2S 224257712446).
  rewrite (Nat.div_mod_eq 224257712448 1048576) at 1.
  rewrite D71ssaX, M71ssaX.
  rewrite (Nat.div_mod_eq 224257712446 1048576).
  rewrite D71ssaY, M71ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E71ssa).
  reflexivity.
Qed.
Lemma REP71a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 224257712446 ++ w
  = (1, 1) :: repeat (1, 2) 224257712448 ++ w.
Proof. intro w. rewrite NUM71ssa. reflexivity. Qed.
Lemma NUM71ta1 : 149972557538 = S (S (S 149972557535)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ta2 : 26232447061 = S 26232447060.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ta3 : 149972557536 = S 149972557535.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E71ssbX : 26232447061 = 1048576 * 25017 + 221269.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71ssbX : 221269 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71ssbX : 26232447061 / 1048576 = 25017.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71ssbX E71ssbX). Qed.
Lemma M71ssbX : 26232447061 mod 1048576 = 221269.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71ssbX E71ssbX). Qed.
Lemma E71ssbY : 26232447059 = 1048576 * 25017 + 221267.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71ssbY : 221267 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71ssbY : 26232447059 / 1048576 = 25017.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71ssbY E71ssbY). Qed.
Lemma M71ssbY : 26232447059 mod 1048576 = 221267.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71ssbY E71ssbY). Qed.
Lemma E71ssb : 221267 + 2 = 221269.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM71ssb : 26232447061 = S (S 26232447059).
Proof.
  rewrite <- (ADD2S 26232447059).
  rewrite (Nat.div_mod_eq 26232447061 1048576) at 1.
  rewrite D71ssbX, M71ssbX.
  rewrite (Nat.div_mod_eq 26232447059 1048576).
  rewrite D71ssbY, M71ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E71ssb).
  reflexivity.
Qed.
Lemma REP71b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 26232447059 ++ w
  = (1, 1) :: repeat (1, 2) 26232447061 ++ w.
Proof. intro w. rewrite NUM71ssb. reflexivity. Qed.
Lemma NUM71tb1 : 3052983444 = S (S (S 3052983441)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tb2 : 1181183951 = S 1181183950.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tb3 : 3052983442 = S 3052983441.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E71sscX : 1181183951 = 1048576 * 1126 + 487375.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71sscX : 487375 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71sscX : 1181183951 / 1048576 = 1126.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71sscX E71sscX). Qed.
Lemma M71sscX : 1181183951 mod 1048576 = 487375.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71sscX E71sscX). Qed.
Lemma E71sscY : 1181183949 = 1048576 * 1126 + 487373.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71sscY : 487373 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71sscY : 1181183949 / 1048576 = 1126.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71sscY E71sscY). Qed.
Lemma M71sscY : 1181183949 mod 1048576 = 487373.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71sscY E71sscY). Qed.
Lemma E71ssc : 487373 + 2 = 487375.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM71ssc : 1181183951 = S (S 1181183949).
Proof.
  rewrite <- (ADD2S 1181183949).
  rewrite (Nat.div_mod_eq 1181183951 1048576) at 1.
  rewrite D71sscX, M71sscX.
  rewrite (Nat.div_mod_eq 1181183949 1048576).
  rewrite D71sscY, M71sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E71ssc).
  reflexivity.
Qed.
Lemma REP71c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1181183949 ++ w
  = (1, 1) :: repeat (1, 2) 1181183951 ++ w.
Proof. intro w. rewrite NUM71ssc. reflexivity. Qed.
Lemma NUM71tc1 : 735811771 = S (S (S 735811768)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tc2 : 83962875 = S 83962874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tc3 : 735811769 = S 735811768.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E71ssdX : 83962875 = 1048576 * 80 + 76795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71ssdX : 76795 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71ssdX : 83962875 / 1048576 = 80.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71ssdX E71ssdX). Qed.
Lemma M71ssdX : 83962875 mod 1048576 = 76795.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71ssdX E71ssdX). Qed.
Lemma E71ssdY : 83962873 = 1048576 * 80 + 76793.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71ssdY : 76793 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71ssdY : 83962873 / 1048576 = 80.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71ssdY E71ssdY). Qed.
Lemma M71ssdY : 83962873 mod 1048576 = 76793.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71ssdY E71ssdY). Qed.
Lemma E71ssd : 76793 + 2 = 76795.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM71ssd : 83962875 = S (S 83962873).
Proof.
  rewrite <- (ADD2S 83962873).
  rewrite (Nat.div_mod_eq 83962875 1048576) at 1.
  rewrite D71ssdX, M71ssdX.
  rewrite (Nat.div_mod_eq 83962873 1048576).
  rewrite D71ssdY, M71ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E71ssd).
  reflexivity.
Qed.
Lemma REP71d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 83962873 ++ w
  = (1, 1) :: repeat (1, 2) 83962875 ++ w.
Proof. intro w. rewrite NUM71ssd. reflexivity. Qed.
Lemma NUM71td1 : 42618613 = S (S (S 42618610)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71td2 : 20005395 = S 20005394.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71td3 : 42618611 = S 42618610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71sse : 20005395 = S (S 20005393).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP71e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20005393 ++ w
  = (1, 1) :: repeat (1, 2) 20005395 ++ w.
Proof. intro w. rewrite NUM71sse. reflexivity. Qed.
Lemma NUM71te1 : 11093051 = S (S (S 11093048)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71te2 : 2675963 = S 2675962.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71te3 : 11093049 = S 11093048.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ssf : 2675963 = S (S 2675961).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP71f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2675961 ++ w
  = (1, 1) :: repeat (1, 2) 2675963 ++ w.
Proof. intro w. rewrite NUM71ssf. reflexivity. Qed.
Lemma NUM71tf1 : 1361450 = S (S (S 1361447)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tf2 : 131450 = S 131449.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tf3 : 1361448 = S 1361447.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ssg : 306490 = S (S 306488).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP71g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 306488 ++ w
  = (1, 1) :: repeat (1, 2) 306490 ++ w.
Proof. intro w. rewrite NUM71ssg. reflexivity. Qed.
Lemma NUM71tg1 : 155863 = S (S (S 155860)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tg2 : 5311 = S 5310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tg3 : 155861 = S 155860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E71sshX : 170533574 = 1048576 * 162 + 664262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71sshX : 664262 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71sshX : 170533574 / 1048576 = 162.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71sshX E71sshX). Qed.
Lemma M71sshX : 170533574 mod 1048576 = 664262.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71sshX E71sshX). Qed.
Lemma E71sshY : 170533572 = 1048576 * 162 + 664260.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71sshY : 664260 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71sshY : 170533572 / 1048576 = 162.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71sshY E71sshY). Qed.
Lemma M71sshY : 170533572 mod 1048576 = 664260.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71sshY E71sshY). Qed.
Lemma E71ssh : 664260 + 2 = 664262.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM71ssh : 170533574 = S (S 170533572).
Proof.
  rewrite <- (ADD2S 170533572).
  rewrite (Nat.div_mod_eq 170533574 1048576) at 1.
  rewrite D71sshX, M71sshX.
  rewrite (Nat.div_mod_eq 170533572 1048576).
  rewrite D71sshY, M71sshY.
  rewrite <- Nat.add_assoc.
  rewrite (E71ssh).
  reflexivity.
Qed.
Lemma REP71h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 170533572 ++ w
  = (1, 1) :: repeat (1, 2) 170533574 ++ w.
Proof. intro w. rewrite NUM71ssh. reflexivity. Qed.
Lemma NUM71th1 : 129714791 = S (S (S 129714788)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71th2 : 25357325 = S 25357324.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71th3 : 129714789 = S 129714788.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ssi : 25357325 = S (S 25357323).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP71i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 25357323 ++ w
  = (1, 1) :: repeat (1, 2) 25357325 ++ w.
Proof. intro w. rewrite NUM71ssi. reflexivity. Qed.
Lemma NUM71ti1 : 3161528 = S (S (S 3161525)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ti2 : 680313 = S 680312.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ti3 : 3161526 = S 3161525.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71ssj : 680313 = S (S 680311).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP71j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 680311 ++ w
  = (1, 1) :: repeat (1, 2) 680313 ++ w.
Proof. intro w. rewrite NUM71ssj. reflexivity. Qed.
Lemma NUM71tj1 : 361650 = S (S (S 361647)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tj2 : 33115 = S 33114.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM71tj3 : 361648 = S 361647.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
