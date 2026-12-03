Require Import List Arith Lia.
Require Import Grind46h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE78 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen78.py).   *)
Lemma E78ssaX : 37374026350768 = 1048576 * 35642649 + 32944.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaX : 32944 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaX : 37374026350768 / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaX E78ssaX). Qed.
Lemma M78ssaX : 37374026350768 mod 1048576 = 32944.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaX E78ssaX). Qed.
Lemma E78ssaY : 37374026350766 = 1048576 * 35642649 + 32942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaY : 32942 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaY : 37374026350766 / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaY E78ssaY). Qed.
Lemma M78ssaY : 37374026350766 mod 1048576 = 32942.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaY E78ssaY). Qed.
Lemma E78ssa : 32942 + 2 = 32944.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssa : 37374026350768 = S (S 37374026350766).
Proof.
  rewrite <- (ADD2S 37374026350766).
  rewrite (Nat.div_mod_eq 37374026350768 1048576) at 1.
  rewrite D78ssaX, M78ssaX.
  rewrite (Nat.div_mod_eq 37374026350766 1048576).
  rewrite D78ssaY, M78ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssa).
  reflexivity.
Qed.
Lemma REP78a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 37374026350766 ++ w
  = (1, 1) :: repeat (1, 2) 37374026350768 ++ w.
Proof. intro w. rewrite NUM78ssa. reflexivity. Qed.
Lemma NUM78ta1 : 26452327195851 = S (S (S 26452327195848)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ta2 : 3919400028609 = S 3919400028608.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ta3 : 26452327195849 = S 26452327195848.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbX : 3919400028609 = 1048576 * 3737831 + 149953.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbX : 149953 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbX : 3919400028609 / 1048576 = 3737831.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbX E78ssbX). Qed.
Lemma M78ssbX : 3919400028609 mod 1048576 = 149953.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbX E78ssbX). Qed.
Lemma E78ssbY : 3919400028607 = 1048576 * 3737831 + 149951.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbY : 149951 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbY : 3919400028607 / 1048576 = 3737831.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbY E78ssbY). Qed.
Lemma M78ssbY : 3919400028607 mod 1048576 = 149951.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbY E78ssbY). Qed.
Lemma E78ssb : 149951 + 2 = 149953.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssb : 3919400028609 = S (S 3919400028607).
Proof.
  rewrite <- (ADD2S 3919400028607).
  rewrite (Nat.div_mod_eq 3919400028609 1048576) at 1.
  rewrite D78ssbX, M78ssbX.
  rewrite (Nat.div_mod_eq 3919400028607 1048576).
  rewrite D78ssbY, M78ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssb).
  reflexivity.
Qed.
Lemma REP78b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3919400028607 ++ w
  = (1, 1) :: repeat (1, 2) 3919400028609 ++ w.
Proof. intro w. rewrite NUM78ssb. reflexivity. Qed.
Lemma NUM78tb1 : 2175495958960 = S (S (S 2175495958957)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tb2 : 116586680769 = S 116586680768.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tb3 : 2175495958958 = S 2175495958957.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sscX : 116586680769 = 1048576 * 111185 + 758209.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscX : 758209 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscX : 116586680769 / 1048576 = 111185.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscX E78sscX). Qed.
Lemma M78sscX : 116586680769 mod 1048576 = 758209.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscX E78sscX). Qed.
Lemma E78sscY : 116586680767 = 1048576 * 111185 + 758207.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscY : 758207 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscY : 116586680767 / 1048576 = 111185.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscY E78sscY). Qed.
Lemma M78sscY : 116586680767 mod 1048576 = 758207.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscY E78sscY). Qed.
Lemma E78ssc : 758207 + 2 = 758209.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssc : 116586680769 = S (S 116586680767).
Proof.
  rewrite <- (ADD2S 116586680767).
  rewrite (Nat.div_mod_eq 116586680769 1048576) at 1.
  rewrite D78sscX, M78sscX.
  rewrite (Nat.div_mod_eq 116586680767 1048576).
  rewrite D78sscY, M78sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssc).
  reflexivity.
Qed.
Lemma REP78c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 116586680767 ++ w
  = (1, 1) :: repeat (1, 2) 116586680769 ++ w.
Proof. intro w. rewrite NUM78ssc. reflexivity. Qed.
Lemma NUM78tc1 : 59610922995 = S (S (S 59610922992)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tc2 : 738785132 = S 738785131.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tc3 : 59610922993 = S 59610922992.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdX : 738785132 = 1048576 * 704 + 587628.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdX : 587628 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdX : 738785132 / 1048576 = 704.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdX E78ssdX). Qed.
Lemma M78ssdX : 738785132 mod 1048576 = 587628.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdX E78ssdX). Qed.
Lemma E78ssdY : 738785130 = 1048576 * 704 + 587626.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdY : 587626 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdY : 738785130 / 1048576 = 704.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdY E78ssdY). Qed.
Lemma M78ssdY : 738785130 mod 1048576 = 587626.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdY E78ssdY). Qed.
Lemma E78ssd : 587626 + 2 = 587628.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssd : 738785132 = S (S 738785130).
Proof.
  rewrite <- (ADD2S 738785130).
  rewrite (Nat.div_mod_eq 738785132 1048576) at 1.
  rewrite D78ssdX, M78ssdX.
  rewrite (Nat.div_mod_eq 738785130 1048576).
  rewrite D78ssdY, M78ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssd).
  reflexivity.
Qed.
Lemma REP78d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 738785130 ++ w
  = (1, 1) :: repeat (1, 2) 738785132 ++ w.
Proof. intro w. rewrite NUM78ssd. reflexivity. Qed.
Lemma NUM78td1 : 53365157 = S (S (S 53365154)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78td2 : 10530727 = S 10530726.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78td3 : 53365155 = S 53365154.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sse : 10530727 = S (S 10530725).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10530725 ++ w
  = (1, 1) :: repeat (1, 2) 10530727 ++ w.
Proof. intro w. rewrite NUM78sse. reflexivity. Qed.
Lemma NUM78te1 : 5292201 = S (S (S 5292198)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78te2 : 1451615 = S 1451614.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78te3 : 5292199 = S 5292198.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssf : 1451615 = S (S 1451613).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1451613 ++ w
  = (1, 1) :: repeat (1, 2) 1451615 ++ w.
Proof. intro w. rewrite NUM78ssf. reflexivity. Qed.
Lemma NUM78tf1 : 783327 = S (S (S 783324)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tf2 : 268955 = S 268954.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tf3 : 783325 = S 783324.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssg : 268955 = S (S 268953).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 268953 ++ w
  = (1, 1) :: repeat (1, 2) 268955 ++ w.
Proof. intro w. rewrite NUM78ssg. reflexivity. Qed.
Lemma NUM78tg1 : 145038 = S (S (S 145035)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tg2 : 12518 = S 12517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tg3 : 145036 = S 145035.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sshX : 1509873968 = 1048576 * 1439 + 973104.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshX : 973104 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshX : 1509873968 / 1048576 = 1439.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshX E78sshX). Qed.
Lemma M78sshX : 1509873968 mod 1048576 = 973104.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshX E78sshX). Qed.
Lemma E78sshY : 1509873966 = 1048576 * 1439 + 973102.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshY : 973102 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshY : 1509873966 / 1048576 = 1439.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshY E78sshY). Qed.
Lemma M78sshY : 1509873966 mod 1048576 = 973102.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshY E78sshY). Qed.
Lemma E78ssh : 973102 + 2 = 973104.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssh : 1509873968 = S (S 1509873966).
Proof.
  rewrite <- (ADD2S 1509873966).
  rewrite (Nat.div_mod_eq 1509873968 1048576) at 1.
  rewrite D78sshX, M78sshX.
  rewrite (Nat.div_mod_eq 1509873966 1048576).
  rewrite D78sshY, M78sshY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssh).
  reflexivity.
Qed.
Lemma REP78h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1509873966 ++ w
  = (1, 1) :: repeat (1, 2) 1509873968 ++ w.
Proof. intro w. rewrite NUM78ssh. reflexivity. Qed.
Lemma NUM78th1 : 762235558 = S (S (S 762235555)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78th2 : 13679375 = S 13679374.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78th3 : 762235556 = S 762235555.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssi : 13679375 = S (S 13679373).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13679373 ++ w
  = (1, 1) :: repeat (1, 2) 13679375 ++ w.
Proof. intro w. rewrite NUM78ssi. reflexivity. Qed.
Lemma NUM78ti1 : 1989529 = S (S (S 1989526)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ti2 : 338872 = S 338871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ti3 : 1989527 = S 1989526.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssj : 338872 = S (S 338870).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 338870 ++ w
  = (1, 1) :: repeat (1, 2) 338872 ++ w.
Proof. intro w. rewrite NUM78ssj. reflexivity. Qed.
Lemma NUM78tj1 : 57839 = S (S (S 57836)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tj2 : 28964 = S 28963.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tj3 : 57837 = S 57836.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssk : 28670536 = S (S 28670534).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 28670534 ++ w
  = (1, 1) :: repeat (1, 2) 28670536 ++ w.
Proof. intro w. rewrite NUM78ssk. reflexivity. Qed.
Lemma NUM78tk1 : 14414961 = S (S (S 14414958)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tk2 : 367836 = S 367835.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tk3 : 14414959 = S 14414958.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssl : 367836 = S (S 367834).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 367834 ++ w
  = (1, 1) :: repeat (1, 2) 367836 ++ w.
Proof. intro w. rewrite NUM78ssl. reflexivity. Qed.
Lemma NUM78tl1 : 2388 = S (S (S 2385)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tl2 : 279 = S 278.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tl3 : 2386 = S 2385.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssm : 735676 = S (S 735674).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 735674 ++ w
  = (1, 1) :: repeat (1, 2) 735676 ++ w.
Proof. intro w. rewrite NUM78ssm. reflexivity. Qed.
Lemma NUM78tm1 : 368389 = S (S (S 368386)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tm2 : 1275 = S 1274.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tm3 : 368387 = S 368386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssn : 1643438 = S (S 1643436).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1643436 ++ w
  = (1, 1) :: repeat (1, 2) 1643438 ++ w.
Proof. intro w. rewrite NUM78ssn. reflexivity. Qed.
Lemma NUM78tn1 : 859868 = S (S (S 859865)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tn2 : 64106 = S 64105.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tn3 : 859866 = S 859865.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sso : 3286880 = S (S 3286878).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3286878 ++ w
  = (1, 1) :: repeat (1, 2) 3286880 ++ w.
Proof. intro w. rewrite NUM78sso. reflexivity. Qed.
Lemma NUM78to1 : 2118657 = S (S (S 2118654)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78to2 : 292929 = S 292928.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78to3 : 2118655 = S 2118654.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssp : 292929 = S (S 292927).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 292927 ++ w
  = (1, 1) :: repeat (1, 2) 292929 ++ w.
Proof. intro w. rewrite NUM78ssp. reflexivity. Qed.
Lemma NUM78tp1 : 148272 = S (S (S 148269)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tp2 : 13529 = S 13528.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tp3 : 148270 = S 148269.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssq : 585862 = S (S 585860).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 585860 ++ w
  = (1, 1) :: repeat (1, 2) 585862 ++ w.
Proof. intro w. rewrite NUM78ssq. reflexivity. Qed.
Lemma NUM78tq1 : 355038 = S (S (S 355035)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tq2 : 60375 = S 60374.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tq3 : 355036 = S 355035.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssrX : 59688368 = 1048576 * 56 + 968112.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssrX : 968112 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssrX : 59688368 / 1048576 = 56.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssrX E78ssrX). Qed.
Lemma M78ssrX : 59688368 mod 1048576 = 968112.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssrX E78ssrX). Qed.
Lemma E78ssrY : 59688366 = 1048576 * 56 + 968110.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssrY : 968110 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssrY : 59688366 / 1048576 = 56.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssrY E78ssrY). Qed.
Lemma M78ssrY : 59688366 mod 1048576 = 968110.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssrY E78ssrY). Qed.
Lemma E78ssr : 968110 + 2 = 968112.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssr : 59688368 = S (S 59688366).
Proof.
  rewrite <- (ADD2S 59688366).
  rewrite (Nat.div_mod_eq 59688368 1048576) at 1.
  rewrite D78ssrX, M78ssrX.
  rewrite (Nat.div_mod_eq 59688366 1048576).
  rewrite D78ssrY, M78ssrY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssr).
  reflexivity.
Qed.
Lemma REP78r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 59688366 ++ w
  = (1, 1) :: repeat (1, 2) 59688368 ++ w.
Proof. intro w. rewrite NUM78ssr. reflexivity. Qed.
Lemma NUM78tr1 : 35605370 = S (S (S 35605367)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tr2 : 4458608 = S 4458607.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tr3 : 35605368 = S 35605367.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sss : 4458608 = S (S 4458606).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4458606 ++ w
  = (1, 1) :: repeat (1, 2) 4458608 ++ w.
Proof. intro w. rewrite NUM78sss. reflexivity. Qed.
Lemma NUM78ts1 : 820147 = S (S (S 820144)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ts2 : 120753 = S 120752.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ts3 : 820145 = S 820144.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sst : 241510 = S (S 241508).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 241508 ++ w
  = (1, 1) :: repeat (1, 2) 241510 ++ w.
Proof. intro w. rewrite NUM78sst. reflexivity. Qed.
Lemma NUM78tt1 : 150330 = S (S (S 150327)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tt2 : 46023 = S 46022.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tt3 : 150328 = S 150327.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssu : 9012836 = S (S 9012834).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9012834 ++ w
  = (1, 1) :: repeat (1, 2) 9012836 ++ w.
Proof. intro w. rewrite NUM78ssu. reflexivity. Qed.
Lemma NUM78tu1 : 4941632 = S (S (S 4941629)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tu2 : 299791 = S 299790.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tu3 : 4941630 = S 4941629.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssv : 299791 = S (S 299789).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 299789 ++ w
  = (1, 1) :: repeat (1, 2) 299791 ++ w.
Proof. intro w. rewrite NUM78ssv. reflexivity. Qed.
Lemma NUM78tv1 : 100093 = S (S (S 100090)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tv2 : 59295 = S 59294.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tv3 : 100091 = S 100090.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssw : 699678 = S (S 699676).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 699676 ++ w
  = (1, 1) :: repeat (1, 2) 699678 ++ w.
Proof. intro w. rewrite NUM78ssw. reflexivity. Qed.
Lemma NUM78tw1 : 359086 = S (S (S 359083)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tw2 : 6646 = S 6645.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tw3 : 359084 = S 359083.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssx : 1399360 = S (S 1399358).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1399358 ++ w
  = (1, 1) :: repeat (1, 2) 1399360 ++ w.
Proof. intro w. rewrite NUM78ssx. reflexivity. Qed.
Lemma NUM78tx1 : 852843 = S (S (S 852840)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tx2 : 120393 = S 120392.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tx3 : 852841 = S 852840.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssy : 240790 = S (S 240788).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 240788 ++ w
  = (1, 1) :: repeat (1, 2) 240790 ++ w.
Proof. intro w. rewrite NUM78ssy. reflexivity. Qed.
Lemma NUM78ty1 : 120658 = S (S (S 120655)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ty2 : 58953 = S 58952.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ty3 : 120656 = S 120655.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sszX : 119376740 = 1048576 * 113 + 887652.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sszX : 887652 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sszX : 119376740 / 1048576 = 113.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sszX E78sszX). Qed.
Lemma M78sszX : 119376740 mod 1048576 = 887652.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sszX E78sszX). Qed.
Lemma E78sszY : 119376738 = 1048576 * 113 + 887650.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sszY : 887650 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sszY : 119376738 / 1048576 = 113.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sszY E78sszY). Qed.
Lemma M78sszY : 119376738 mod 1048576 = 887650.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sszY E78sszY). Qed.
Lemma E78ssz : 887650 + 2 = 887652.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssz : 119376740 = S (S 119376738).
Proof.
  rewrite <- (ADD2S 119376738).
  rewrite (Nat.div_mod_eq 119376740 1048576) at 1.
  rewrite D78sszX, M78sszX.
  rewrite (Nat.div_mod_eq 119376738 1048576).
  rewrite D78sszY, M78sszY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssz).
  reflexivity.
Qed.
Lemma REP78z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 119376738 ++ w
  = (1, 1) :: repeat (1, 2) 119376740 ++ w.
Proof. intro w. rewrite NUM78ssz. reflexivity. Qed.
Lemma NUM78tz1 : 68350845 = S (S (S 68350842)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tz2 : 18025675 = S 18025674.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tz3 : 68350843 = S 68350842.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssaa : 18025675 = S (S 18025673).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18025673 ++ w
  = (1, 1) :: repeat (1, 2) 18025675 ++ w.
Proof. intro w. rewrite NUM78ssaa. reflexivity. Qed.
Lemma NUM78taa1 : 9156803 = S (S (S 9156800)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taa2 : 2929195 = S 2929194.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taa3 : 9156801 = S 9156800.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssab : 2929195 = S (S 2929193).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ab : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2929193 ++ w
  = (1, 1) :: repeat (1, 2) 2929195 ++ w.
Proof. intro w. rewrite NUM78ssab. reflexivity. Qed.
Lemma NUM78tab1 : 1880944 = S (S (S 1880941)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tab2 : 243539 = S 243538.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tab3 : 1880942 = S 1880941.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssac : 243539 = S (S 243537).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ac : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 243537 ++ w
  = (1, 1) :: repeat (1, 2) 243539 ++ w.
Proof. intro w. rewrite NUM78ssac. reflexivity. Qed.
Lemma NUM78tac1 : 117909 = S (S (S 117906)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tac2 : 72244 = S 72243.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tac3 : 117907 = S 117906.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssad : 604990 = S (S 604988).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ad : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 604988 ++ w
  = (1, 1) :: repeat (1, 2) 604990 ++ w.
Proof. intro w. rewrite NUM78ssad. reflexivity. Qed.
Lemma NUM78tad1 : 315783 = S (S (S 315780)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tad2 : 11491 = S 11490.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tad3 : 315781 = S 315780.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssaeX : 3019747940 = 1048576 * 2879 + 897636.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaeX : 897636 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaeX : 3019747940 / 1048576 = 2879.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaeX E78ssaeX). Qed.
Lemma M78ssaeX : 3019747940 mod 1048576 = 897636.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaeX E78ssaeX). Qed.
Lemma E78ssaeY : 3019747938 = 1048576 * 2879 + 897634.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaeY : 897634 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaeY : 3019747938 / 1048576 = 2879.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaeY E78ssaeY). Qed.
Lemma M78ssaeY : 3019747938 mod 1048576 = 897634.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaeY E78ssaeY). Qed.
Lemma E78ssae : 897634 + 2 = 897636.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssae : 3019747940 = S (S 3019747938).
Proof.
  rewrite <- (ADD2S 3019747938).
  rewrite (Nat.div_mod_eq 3019747940 1048576) at 1.
  rewrite D78ssaeX, M78ssaeX.
  rewrite (Nat.div_mod_eq 3019747938 1048576).
  rewrite D78ssaeY, M78ssaeY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssae).
  reflexivity.
Qed.
Lemma REP78ae : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3019747938 ++ w
  = (1, 1) :: repeat (1, 2) 3019747940 ++ w.
Proof. intro w. rewrite NUM78ssae. reflexivity. Qed.
Lemma NUM78tae1 : 1829279479 = S (S (S 1829279476)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tae2 : 271052975 = S 271052974.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tae3 : 1829279477 = S 1829279476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssafX : 271052975 = 1048576 * 258 + 520367.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssafX : 520367 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssafX : 271052975 / 1048576 = 258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssafX E78ssafX). Qed.
Lemma M78ssafX : 271052975 mod 1048576 = 520367.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssafX E78ssafX). Qed.
Lemma E78ssafY : 271052973 = 1048576 * 258 + 520365.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssafY : 520365 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssafY : 271052973 / 1048576 = 258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssafY E78ssafY). Qed.
Lemma M78ssafY : 271052973 mod 1048576 = 520365.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssafY E78ssafY). Qed.
Lemma E78ssaf : 520365 + 2 = 520367.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssaf : 271052975 = S (S 271052973).
Proof.
  rewrite <- (ADD2S 271052973).
  rewrite (Nat.div_mod_eq 271052975 1048576) at 1.
  rewrite D78ssafX, M78ssafX.
  rewrite (Nat.div_mod_eq 271052973 1048576).
  rewrite D78ssafY, M78ssafY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssaf).
  reflexivity.
Qed.
Lemma REP78af : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 271052973 ++ w
  = (1, 1) :: repeat (1, 2) 271052975 ++ w.
Proof. intro w. rewrite NUM78ssaf. reflexivity. Qed.
Lemma NUM78taf1 : 158726504 = S (S (S 158726501)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taf2 : 23884069 = S 23884068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taf3 : 158726502 = S 158726501.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssag : 23884069 = S (S 23884067).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ag : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 23884067 ++ w
  = (1, 1) :: repeat (1, 2) 23884069 ++ w.
Proof. intro w. rewrite NUM78ssag. reflexivity. Qed.
Lemma NUM78tag1 : 3113076 = S (S (S 3113073)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tag2 : 1334341 = S 1334340.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tag3 : 3113074 = S 3113073.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssah : 1334341 = S (S 1334339).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ah : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1334339 ++ w
  = (1, 1) :: repeat (1, 2) 1334341 ++ w.
Proof. intro w. rewrite NUM78ssah. reflexivity. Qed.
Lemma NUM78tah1 : 719690 = S (S (S 719687)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tah2 : 63583 = S 63582.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tah3 : 719688 = S 719687.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssaiX : 47768142 = 1048576 * 45 + 582222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaiX : 582222 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaiX : 47768142 / 1048576 = 45.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaiX E78ssaiX). Qed.
Lemma M78ssaiX : 47768142 mod 1048576 = 582222.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaiX E78ssaiX). Qed.
Lemma E78ssaiY : 47768140 = 1048576 * 45 + 582220.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaiY : 582220 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaiY : 47768140 / 1048576 = 45.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaiY E78ssaiY). Qed.
Lemma M78ssaiY : 47768140 mod 1048576 = 582220.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaiY E78ssaiY). Qed.
Lemma E78ssai : 582220 + 2 = 582222.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssai : 47768142 = S (S 47768140).
Proof.
  rewrite <- (ADD2S 47768140).
  rewrite (Nat.div_mod_eq 47768142 1048576) at 1.
  rewrite D78ssaiX, M78ssaiX.
  rewrite (Nat.div_mod_eq 47768140 1048576).
  rewrite D78ssaiY, M78ssaiY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssai).
  reflexivity.
Qed.
Lemma REP78ai : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 47768140 ++ w
  = (1, 1) :: repeat (1, 2) 47768142 ++ w.
Proof. intro w. rewrite NUM78ssai. reflexivity. Qed.
Lemma NUM78tai1 : 24328460 = S (S (S 24328457)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tai2 : 2668685 = S 2668684.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tai3 : 24328458 = S 24328457.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssaj : 2668685 = S (S 2668683).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78aj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2668683 ++ w
  = (1, 1) :: repeat (1, 2) 2668685 ++ w.
Proof. intro w. rewrite NUM78ssaj. reflexivity. Qed.
Lemma NUM78taj1 : 1634820 = S (S (S 1634817)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taj2 : 292043 = S 292042.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taj3 : 1634818 = S 1634817.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssak : 292043 = S (S 292041).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ak : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 292041 ++ w
  = (1, 1) :: repeat (1, 2) 292043 ++ w.
Proof. intro w. rewrite NUM78ssak. reflexivity. Qed.
Lemma NUM78tak1 : 184215 = S (S (S 184212)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tak2 : 22559 = S 22558.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tak3 : 184213 = S 184212.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssal : 5337374 = S (S 5337372).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78al : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5337372 ++ w
  = (1, 1) :: repeat (1, 2) 5337374 ++ w.
Proof. intro w. rewrite NUM78ssal. reflexivity. Qed.
Lemma NUM78tal1 : 3719416 = S (S (S 3719413)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tal2 : 616809 = S 616808.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tal3 : 3719414 = S 3719413.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssam : 616809 = S (S 616807).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78am : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 616807 ++ w
  = (1, 1) :: repeat (1, 2) 616809 ++ w.
Proof. intro w. rewrite NUM78ssam. reflexivity. Qed.
Lemma NUM78tam1 : 407215 = S (S (S 407212)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tam2 : 66542 = S 66541.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tam3 : 407213 = S 407212.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssan : 1237092 = S (S 1237090).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78an : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1237090 ++ w
  = (1, 1) :: repeat (1, 2) 1237092 ++ w.
Proof. intro w. rewrite NUM78ssan. reflexivity. Qed.
Lemma NUM78tan1 : 887469 = S (S (S 887466)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tan2 : 170383 = S 170382.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tan3 : 887467 = S 887466.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssaoX : 542105954 = 1048576 * 516 + 1040738.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaoX : 1040738 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaoX : 542105954 / 1048576 = 516.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaoX E78ssaoX). Qed.
Lemma M78ssaoX : 542105954 mod 1048576 = 1040738.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaoX E78ssaoX). Qed.
Lemma E78ssaoY : 542105952 = 1048576 * 516 + 1040736.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssaoY : 1040736 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssaoY : 542105952 / 1048576 = 516.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssaoY E78ssaoY). Qed.
Lemma M78ssaoY : 542105952 mod 1048576 = 1040736.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssaoY E78ssaoY). Qed.
Lemma E78ssao : 1040736 + 2 = 1040738.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssao : 542105954 = S (S 542105952).
Proof.
  rewrite <- (ADD2S 542105952).
  rewrite (Nat.div_mod_eq 542105954 1048576) at 1.
  rewrite D78ssaoX, M78ssaoX.
  rewrite (Nat.div_mod_eq 542105952 1048576).
  rewrite D78ssaoY, M78ssaoY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssao).
  reflexivity.
Qed.
Lemma REP78ao : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 542105952 ++ w
  = (1, 1) :: repeat (1, 2) 542105954 ++ w.
Proof. intro w. rewrite NUM78ssao. reflexivity. Qed.
Lemma NUM78tao1 : 286475052 = S (S (S 286475049)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tao2 : 95536287 = S 95536286.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tao3 : 286475050 = S 286475049.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssapX : 95536287 = 1048576 * 91 + 115871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssapX : 115871 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssapX : 95536287 / 1048576 = 91.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssapX E78ssapX). Qed.
Lemma M78ssapX : 95536287 mod 1048576 = 115871.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssapX E78ssapX). Qed.
Lemma E78ssapY : 95536285 = 1048576 * 91 + 115869.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssapY : 115869 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssapY : 95536285 / 1048576 = 91.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssapY E78ssapY). Qed.
Lemma M78ssapY : 95536285 mod 1048576 = 115869.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssapY E78ssapY). Qed.
Lemma E78ssap : 115869 + 2 = 115871.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssap : 95536287 = S (S 95536285).
Proof.
  rewrite <- (ADD2S 95536285).
  rewrite (Nat.div_mod_eq 95536287 1048576) at 1.
  rewrite D78ssapX, M78ssapX.
  rewrite (Nat.div_mod_eq 95536285 1048576).
  rewrite D78ssapY, M78ssapY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssap).
  reflexivity.
Qed.
Lemma REP78ap : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 95536285 ++ w
  = (1, 1) :: repeat (1, 2) 95536287 ++ w.
Proof. intro w. rewrite NUM78ssap. reflexivity. Qed.
Lemma NUM78tap1 : 56084479 = S (S (S 56084476)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tap2 : 10674751 = S 10674750.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tap3 : 56084477 = S 56084476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssaq : 10674751 = S (S 10674749).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78aq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10674749 ++ w
  = (1, 1) :: repeat (1, 2) 10674751 ++ w.
Proof. intro w. rewrite NUM78ssaq. reflexivity. Qed.
Lemma NUM78taq1 : 5348983 = S (S (S 5348980)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taq2 : 3020887 = S 3020886.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taq3 : 5348981 = S 5348980.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssarX : 6242457500 = 1048576 * 5953 + 284572.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssarX : 284572 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssarX : 6242457500 / 1048576 = 5953.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssarX E78ssarX). Qed.
Lemma M78ssarX : 6242457500 mod 1048576 = 284572.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssarX E78ssarX). Qed.
Lemma E78ssarY : 6242457498 = 1048576 * 5953 + 284570.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssarY : 284570 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssarY : 6242457498 / 1048576 = 5953.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssarY E78ssarY). Qed.
Lemma M78ssarY : 6242457498 mod 1048576 = 284570.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssarY E78ssarY). Qed.
Lemma E78ssar : 284570 + 2 = 284572.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssar : 6242457500 = S (S 6242457498).
Proof.
  rewrite <- (ADD2S 6242457498).
  rewrite (Nat.div_mod_eq 6242457500 1048576) at 1.
  rewrite D78ssarX, M78ssarX.
  rewrite (Nat.div_mod_eq 6242457498 1048576).
  rewrite D78ssarY, M78ssarY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssar).
  reflexivity.
Qed.
Lemma REP78ar : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6242457498 ++ w
  = (1, 1) :: repeat (1, 2) 6242457500 ++ w.
Proof. intro w. rewrite NUM78ssar. reflexivity. Qed.
Lemma NUM78tar1 : 4103959852 = S (S (S 4103959849)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tar2 : 637508429 = S 637508428.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tar3 : 4103959850 = S 4103959849.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssasX : 637508429 = 1048576 * 607 + 1022797.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssasX : 1022797 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssasX : 637508429 / 1048576 = 607.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssasX E78ssasX). Qed.
Lemma M78ssasX : 637508429 mod 1048576 = 1022797.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssasX E78ssasX). Qed.
Lemma E78ssasY : 637508427 = 1048576 * 607 + 1022795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssasY : 1022795 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssasY : 637508427 / 1048576 = 607.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssasY E78ssasY). Qed.
Lemma M78ssasY : 637508427 mod 1048576 = 1022795.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssasY E78ssasY). Qed.
Lemma E78ssas : 1022795 + 2 = 1022797.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssas : 637508429 = S (S 637508427).
Proof.
  rewrite <- (ADD2S 637508427).
  rewrite (Nat.div_mod_eq 637508429 1048576) at 1.
  rewrite D78ssasX, M78ssasX.
  rewrite (Nat.div_mod_eq 637508427 1048576).
  rewrite D78ssasY, M78ssasY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssas).
  reflexivity.
Qed.
Lemma REP78as : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 637508427 ++ w
  = (1, 1) :: repeat (1, 2) 637508429 ++ w.
Proof. intro w. rewrite NUM78ssas. reflexivity. Qed.
Lemma NUM78tas1 : 225807551 = S (S (S 225807548)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tas2 : 122234775 = S 122234774.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tas3 : 225807549 = S 225807548.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssatX : 12484915004 = 1048576 * 11906 + 569148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssatX : 569148 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssatX : 12484915004 / 1048576 = 11906.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssatX E78ssatX). Qed.
Lemma M78ssatX : 12484915004 mod 1048576 = 569148.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssatX E78ssatX). Qed.
Lemma E78ssatY : 12484915002 = 1048576 * 11906 + 569146.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssatY : 569146 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssatY : 12484915002 / 1048576 = 11906.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssatY E78ssatY). Qed.
Lemma M78ssatY : 12484915002 mod 1048576 = 569146.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssatY E78ssatY). Qed.
Lemma E78ssat : 569146 + 2 = 569148.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssat : 12484915004 = S (S 12484915002).
Proof.
  rewrite <- (ADD2S 12484915002).
  rewrite (Nat.div_mod_eq 12484915004 1048576) at 1.
  rewrite D78ssatX, M78ssatX.
  rewrite (Nat.div_mod_eq 12484915002 1048576).
  rewrite D78ssatY, M78ssatY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssat).
  reflexivity.
Qed.
Lemma REP78at : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 12484915002 ++ w
  = (1, 1) :: repeat (1, 2) 12484915004 ++ w.
Proof. intro w. rewrite NUM78ssat. reflexivity. Qed.
Lemma NUM78tat1 : 9071400491 = S (S (S 9071400488)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tat2 : 1500824411 = S 1500824410.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tat3 : 9071400489 = S 9071400488.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssauX : 1500824411 = 1048576 * 1431 + 312155.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssauX : 312155 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssauX : 1500824411 / 1048576 = 1431.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssauX E78ssauX). Qed.
Lemma M78ssauX : 1500824411 mod 1048576 = 312155.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssauX E78ssauX). Qed.
Lemma E78ssauY : 1500824409 = 1048576 * 1431 + 312153.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssauY : 312153 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssauY : 1500824409 / 1048576 = 1431.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssauY E78ssauY). Qed.
Lemma M78ssauY : 1500824409 mod 1048576 = 312153.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssauY E78ssauY). Qed.
Lemma E78ssau : 312153 + 2 = 312155.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssau : 1500824411 = S (S 1500824409).
Proof.
  rewrite <- (ADD2S 1500824409).
  rewrite (Nat.div_mod_eq 1500824411 1048576) at 1.
  rewrite D78ssauX, M78ssauX.
  rewrite (Nat.div_mod_eq 1500824409 1048576).
  rewrite D78ssauY, M78ssauY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssau).
  reflexivity.
Qed.
Lemma REP78au : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1500824409 ++ w
  = (1, 1) :: repeat (1, 2) 1500824411 ++ w.
Proof. intro w. rewrite NUM78ssau. reflexivity. Qed.
Lemma NUM78tau1 : 759743204 = S (S (S 759743201)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tau2 : 13695638 = S 13695637.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tau3 : 759743202 = S 759743201.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssav : 13695638 = S (S 13695636).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78av : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13695636 ++ w
  = (1, 1) :: repeat (1, 2) 13695638 ++ w.
Proof. intro w. rewrite NUM78ssav. reflexivity. Qed.
Lemma NUM78tav1 : 1598856 = S (S (S 1598853)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tav2 : 182172 = S 182171.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tav3 : 1598854 = S 1598853.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssaw : 182172 = S (S 182170).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78aw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 182170 ++ w
  = (1, 1) :: repeat (1, 2) 182172 ++ w.
Proof. intro w. rewrite NUM78ssaw. reflexivity. Qed.
Lemma NUM78taw1 : 4029 = S (S (S 4026)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taw2 : 2316 = S 2315.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taw3 : 4027 = S 4026.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssax : 368376 = S (S 368374).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ax : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 368374 ++ w
  = (1, 1) :: repeat (1, 2) 368376 ++ w.
Proof. intro w. rewrite NUM78ssax. reflexivity. Qed.
Lemma NUM78tax1 : 184488 = S (S (S 184485)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tax2 : 266 = S 265.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tax3 : 184486 = S 184485.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssay : 27391280 = S (S 27391278).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ay : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 27391278 ++ w
  = (1, 1) :: repeat (1, 2) 27391280 ++ w.
Proof. intro w. rewrite NUM78ssay. reflexivity. Qed.
Lemma NUM78tay1 : 14193393 = S (S (S 14193390)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tay2 : 736755 = S 736754.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tay3 : 14193391 = S 14193390.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssaz : 736755 = S (S 736753).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78az : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 736753 ++ w
  = (1, 1) :: repeat (1, 2) 736755 ++ w.
Proof. intro w. rewrite NUM78ssaz. reflexivity. Qed.
Lemma NUM78taz1 : 369131 = S (S (S 369128)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taz2 : 115069 = S 115068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78taz3 : 369129 = S 369128.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssba : 1612504 = S (S 1612502).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ba : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1612502 ++ w
  = (1, 1) :: repeat (1, 2) 1612504 ++ w.
Proof. intro w. rewrite NUM78ssba. reflexivity. Qed.
Lemma NUM78tba1 : 966897 = S (S (S 966894)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tba2 : 132768 = S 132767.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tba3 : 966895 = S 966894.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbb : 294034 = S (S 294032).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 294032 ++ w
  = (1, 1) :: repeat (1, 2) 294034 ++ w.
Proof. intro w. rewrite NUM78ssbb. reflexivity. Qed.
Lemma NUM78tbb1 : 149423 = S (S (S 149420)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbb2 : 3897 = S 3896.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbb3 : 149421 = S 149420.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbc : 3338300 = S (S 3338298).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3338298 ++ w
  = (1, 1) :: repeat (1, 2) 3338300 ++ w.
Proof. intro w. rewrite NUM78ssbc. reflexivity. Qed.
Lemma NUM78tbc1 : 2220800 = S (S (S 2220797)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbc2 : 368638 = S 368637.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbc3 : 2220798 = S 2220797.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbd : 368638 = S (S 368636).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 368636 ++ w
  = (1, 1) :: repeat (1, 2) 368638 ++ w.
Proof. intro w. rewrite NUM78ssbd. reflexivity. Qed.
Lemma NUM78tbd1 : 39355 = S (S (S 39352)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbd2 : 12389 = S 12388.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbd3 : 39353 = S 39352.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbeX : 57600832 = 1048576 * 54 + 977728.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbeX : 977728 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbeX : 57600832 / 1048576 = 54.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbeX E78ssbeX). Qed.
Lemma M78ssbeX : 57600832 mod 1048576 = 977728.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbeX E78ssbeX). Qed.
Lemma E78ssbeY : 57600830 = 1048576 * 54 + 977726.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbeY : 977726 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbeY : 57600830 / 1048576 = 54.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbeY E78ssbeY). Qed.
Lemma M78ssbeY : 57600830 mod 1048576 = 977726.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbeY E78ssbeY). Qed.
Lemma E78ssbe : 977726 + 2 = 977728.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbe : 57600832 = S (S 57600830).
Proof.
  rewrite <- (ADD2S 57600830).
  rewrite (Nat.div_mod_eq 57600832 1048576) at 1.
  rewrite D78ssbeX, M78ssbeX.
  rewrite (Nat.div_mod_eq 57600830 1048576).
  rewrite D78ssbeY, M78ssbeY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbe).
  reflexivity.
Qed.
Lemma REP78be : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 57600830 ++ w
  = (1, 1) :: repeat (1, 2) 57600832 ++ w.
Proof. intro w. rewrite NUM78ssbe. reflexivity. Qed.
Lemma NUM78tbe1 : 34067884 = S (S (S 34067881)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbe2 : 4821821 = S 4821820.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbe3 : 34067882 = S 34067881.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbf : 4821821 = S (S 4821819).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4821819 ++ w
  = (1, 1) :: repeat (1, 2) 4821821 ++ w.
Proof. intro w. rewrite NUM78ssbf. reflexivity. Qed.
Lemma NUM78tbf1 : 751853 = S (S (S 751850)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbf2 : 393420 = S 393419.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbf3 : 751851 = S 751850.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbg : 10395498 = S (S 10395496).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10395496 ++ w
  = (1, 1) :: repeat (1, 2) 10395498 ++ w.
Proof. intro w. rewrite NUM78ssbg. reflexivity. Qed.
Lemma NUM78tbg1 : 5215241 = S (S (S 5215238)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbg2 : 12462 = S 12461.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbg3 : 5215239 = S 5215238.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbh : 317224 = S (S 317222).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 317222 ++ w
  = (1, 1) :: repeat (1, 2) 317224 ++ w.
Proof. intro w. rewrite NUM78ssbh. reflexivity. Qed.
Lemma NUM78tbh1 : 167296 = S (S (S 167293)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbh2 : 19267 = S 19266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbh3 : 167294 = S 167293.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbi : 634452 = S (S 634450).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 634450 ++ w
  = (1, 1) :: repeat (1, 2) 634452 ++ w.
Proof. intro w. rewrite NUM78ssbi. reflexivity. Qed.
Lemma NUM78tbi1 : 367401 = S (S (S 367398)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbi2 : 89197 = S 89196.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbi3 : 367399 = S 367398.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbjX : 115201668 = 1048576 * 109 + 906884.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbjX : 906884 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbjX : 115201668 / 1048576 = 109.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbjX E78ssbjX). Qed.
Lemma M78ssbjX : 115201668 mod 1048576 = 906884.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbjX E78ssbjX). Qed.
Lemma E78ssbjY : 115201666 = 1048576 * 109 + 906882.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbjY : 906882 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbjY : 115201666 / 1048576 = 109.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbjY E78ssbjY). Qed.
Lemma M78ssbjY : 115201666 mod 1048576 = 906882.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbjY E78ssbjY). Qed.
Lemma E78ssbj : 906882 + 2 = 906884.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbj : 115201668 = S (S 115201666).
Proof.
  rewrite <- (ADD2S 115201666).
  rewrite (Nat.div_mod_eq 115201668 1048576) at 1.
  rewrite D78ssbjX, M78ssbjX.
  rewrite (Nat.div_mod_eq 115201666 1048576).
  rewrite D78ssbjY, M78ssbjY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbj).
  reflexivity.
Qed.
Lemma REP78bj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 115201666 ++ w
  = (1, 1) :: repeat (1, 2) 115201668 ++ w.
Proof. intro w. rewrite NUM78ssbj. reflexivity. Qed.
Lemma NUM78tbj1 : 61234073 = S (S (S 61234070)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbj2 : 23618087 = S 23618086.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbj3 : 61234071 = S 61234070.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbk : 23618087 = S (S 23618085).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 23618085 ++ w
  = (1, 1) :: repeat (1, 2) 23618087 ++ w.
Proof. intro w. rewrite NUM78ssbk. reflexivity. Qed.
Lemma NUM78tbk1 : 11853410 = S (S (S 11853407)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbk2 : 812850 = S 812849.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbk3 : 11853408 = S 11853407.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbl : 812850 = S (S 812848).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 812848 ++ w
  = (1, 1) :: repeat (1, 2) 812850 ++ w.
Proof. intro w. rewrite NUM78ssbl. reflexivity. Qed.
Lemma NUM78tbl1 : 110972 = S (S (S 110969)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbl2 : 16019 = S 16018.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbl3 : 110970 = S 110969.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbm : 1625704 = S (S 1625702).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1625702 ++ w
  = (1, 1) :: repeat (1, 2) 1625704 ++ w.
Proof. intro w. rewrite NUM78ssbm. reflexivity. Qed.
Lemma NUM78tbm1 : 816831 = S (S (S 816828)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbm2 : 81195 = S 81194.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbm3 : 816829 = S 816828.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbnX : 3001648826 = 1048576 * 2862 + 624314.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbnX : 624314 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbnX : 3001648826 / 1048576 = 2862.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbnX E78ssbnX). Qed.
Lemma M78ssbnX : 3001648826 mod 1048576 = 624314.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbnX E78ssbnX). Qed.
Lemma E78ssbnY : 3001648824 = 1048576 * 2862 + 624312.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbnY : 624312 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbnY : 3001648824 / 1048576 = 2862.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbnY E78ssbnY). Qed.
Lemma M78ssbnY : 3001648824 mod 1048576 = 624312.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbnY E78ssbnY). Qed.
Lemma E78ssbn : 624312 + 2 = 624314.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbn : 3001648826 = S (S 3001648824).
Proof.
  rewrite <- (ADD2S 3001648824).
  rewrite (Nat.div_mod_eq 3001648826 1048576) at 1.
  rewrite D78ssbnX, M78ssbnX.
  rewrite (Nat.div_mod_eq 3001648824 1048576).
  rewrite D78ssbnY, M78ssbnY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbn).
  reflexivity.
Qed.
Lemma REP78bn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3001648824 ++ w
  = (1, 1) :: repeat (1, 2) 3001648826 ++ w.
Proof. intro w. rewrite NUM78ssbn. reflexivity. Qed.
Lemma NUM78tbn1 : 1832788770 = S (S (S 1832788767)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbn2 : 244401235 = S 244401234.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbn3 : 1832788768 = S 1832788767.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssboX : 244401235 = 1048576 * 233 + 83027.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssboX : 83027 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssboX : 244401235 / 1048576 = 233.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssboX E78ssboX). Qed.
Lemma M78ssboX : 244401235 mod 1048576 = 83027.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssboX E78ssboX). Qed.
Lemma E78ssboY : 244401233 = 1048576 * 233 + 83025.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssboY : 83025 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssboY : 244401233 / 1048576 = 233.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssboY E78ssboY). Qed.
Lemma M78ssboY : 244401233 mod 1048576 = 83025.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssboY E78ssboY). Qed.
Lemma E78ssbo : 83025 + 2 = 83027.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbo : 244401235 = S (S 244401233).
Proof.
  rewrite <- (ADD2S 244401233).
  rewrite (Nat.div_mod_eq 244401235 1048576) at 1.
  rewrite D78ssboX, M78ssboX.
  rewrite (Nat.div_mod_eq 244401233 1048576).
  rewrite D78ssboY, M78ssboY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbo).
  reflexivity.
Qed.
Lemma REP78bo : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 244401233 ++ w
  = (1, 1) :: repeat (1, 2) 244401235 ++ w.
Proof. intro w. rewrite NUM78ssbo. reflexivity. Qed.
Lemma NUM78tbo1 : 162437846 = S (S (S 162437843)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbo2 : 30594384 = S 30594383.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbo3 : 162437844 = S 162437843.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbp : 30594384 = S (S 30594382).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 30594382 ++ w
  = (1, 1) :: repeat (1, 2) 30594384 ++ w.
Proof. intro w. rewrite NUM78ssbp. reflexivity. Qed.
Lemma NUM78tbp1 : 3581059 = S (S (S 3581056)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbp2 : 1950496 = S 1950495.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbp3 : 3581057 = S 3581056.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbqX : 488802474 = 1048576 * 466 + 166058.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbqX : 166058 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbqX : 488802474 / 1048576 = 466.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbqX E78ssbqX). Qed.
Lemma M78ssbqX : 488802474 mod 1048576 = 166058.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbqX E78ssbqX). Qed.
Lemma E78ssbqY : 488802472 = 1048576 * 466 + 166056.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbqY : 166056 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbqY : 488802472 / 1048576 = 466.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbqY E78ssbqY). Qed.
Lemma M78ssbqY : 488802472 mod 1048576 = 166056.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbqY E78ssbqY). Qed.
Lemma E78ssbq : 166056 + 2 = 166058.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbq : 488802474 = S (S 488802472).
Proof.
  rewrite <- (ADD2S 488802472).
  rewrite (Nat.div_mod_eq 488802474 1048576) at 1.
  rewrite D78ssbqX, M78ssbqX.
  rewrite (Nat.div_mod_eq 488802472 1048576).
  rewrite D78ssbqY, M78ssbqY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbq).
  reflexivity.
Qed.
Lemma REP78bq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 488802472 ++ w
  = (1, 1) :: repeat (1, 2) 488802474 ++ w.
Proof. intro w. rewrite NUM78ssbq. reflexivity. Qed.
Lemma NUM78tbq1 : 345650310 = S (S (S 345650307)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbq2 : 64769829 = S 64769828.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbq3 : 345650308 = S 345650307.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbrX : 64769829 = 1048576 * 61 + 806693.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbrX : 806693 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbrX : 64769829 / 1048576 = 61.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbrX E78ssbrX). Qed.
Lemma M78ssbrX : 64769829 mod 1048576 = 806693.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbrX E78ssbrX). Qed.
Lemma E78ssbrY : 64769827 = 1048576 * 61 + 806691.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbrY : 806691 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbrY : 64769827 / 1048576 = 61.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbrY E78ssbrY). Qed.
Lemma M78ssbrY : 64769827 mod 1048576 = 806691.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbrY E78ssbrY). Qed.
Lemma E78ssbr : 806691 + 2 = 806693.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbr : 64769829 = S (S 64769827).
Proof.
  rewrite <- (ADD2S 64769827).
  rewrite (Nat.div_mod_eq 64769829 1048576) at 1.
  rewrite D78ssbrX, M78ssbrX.
  rewrite (Nat.div_mod_eq 64769827 1048576).
  rewrite D78ssbrY, M78ssbrY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbr).
  reflexivity.
Qed.
Lemma REP78br : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 64769827 ++ w
  = (1, 1) :: repeat (1, 2) 64769829 ++ w.
Proof. intro w. rewrite NUM78ssbr. reflexivity. Qed.
Lemma NUM78tbr1 : 32544880 = S (S (S 32544877)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbr2 : 203799 = S 203798.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbr3 : 32544878 = S 32544877.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbs : 203799 = S (S 203797).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 203797 ++ w
  = (1, 1) :: repeat (1, 2) 203799 ++ w.
Proof. intro w. rewrite NUM78ssbs. reflexivity. Qed.
Lemma NUM78tbs1 : 59139 = S (S (S 59136)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbs2 : 30835 = S 30834.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbs3 : 59137 = S 59136.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbt : 466740 = S (S 466738).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bt : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 466738 ++ w
  = (1, 1) :: repeat (1, 2) 466740 ++ w.
Proof. intro w. rewrite NUM78ssbt. reflexivity. Qed.
Lemma NUM78tbt1 : 234634 = S (S (S 234631)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbt2 : 3253 = S 3252.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbt3 : 234632 = S 234631.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbu : 933484 = S (S 933482).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 933482 ++ w
  = (1, 1) :: repeat (1, 2) 933484 ++ w.
Proof. intro w. rewrite NUM78ssbu. reflexivity. Qed.
Lemma NUM78tbu1 : 478937 = S (S (S 478934)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbu2 : 130893 = S 130892.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbu3 : 478935 = S 478934.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbv : 2084120 = S (S 2084118).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2084118 ++ w
  = (1, 1) :: repeat (1, 2) 2084120 ++ w.
Proof. intro w. rewrite NUM78ssbv. reflexivity. Qed.
Lemma NUM78tbv1 : 1195274 = S (S (S 1195271)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbv2 : 140974 = S 140973.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbv3 : 1195272 = S 1195271.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbw : 333710 = S (S 333708).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 333708 ++ w
  = (1, 1) :: repeat (1, 2) 333710 ++ w.
Proof. intro w. rewrite NUM78ssbw. reflexivity. Qed.
Lemma NUM78tbw1 : 170742 = S (S (S 170739)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbw2 : 3244 = S 3243.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbw3 : 170740 = S 170739.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssbx : 4168244 = S (S 4168242).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78bx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4168242 ++ w
  = (1, 1) :: repeat (1, 2) 4168244 ++ w.
Proof. intro w. rewrite NUM78ssbx. reflexivity. Qed.
Lemma NUM78tbx1 : 2330021 = S (S (S 2330018)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbx2 : 667423 = S 667422.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbx3 : 2330019 = S 2330018.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssby : 667423 = S (S 667421).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78by : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 667421 ++ w
  = (1, 1) :: repeat (1, 2) 667423 ++ w.
Proof. intro w. rewrite NUM78ssby. reflexivity. Qed.
Lemma NUM78tby1 : 399043 = S (S (S 399040)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tby2 : 57783 = S 57782.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tby3 : 399041 = S 399040.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssbzX : 244792725438 = 1048576 * 233452 + 561086.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbzX : 561086 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbzX : 244792725438 / 1048576 = 233452.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbzX E78ssbzX). Qed.
Lemma M78ssbzX : 244792725438 mod 1048576 = 561086.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbzX E78ssbzX). Qed.
Lemma E78ssbzY : 244792725436 = 1048576 * 233452 + 561084.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssbzY : 561084 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssbzY : 244792725436 / 1048576 = 233452.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssbzY E78ssbzY). Qed.
Lemma M78ssbzY : 244792725436 mod 1048576 = 561084.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssbzY E78ssbzY). Qed.
Lemma E78ssbz : 561084 + 2 = 561086.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssbz : 244792725438 = S (S 244792725436).
Proof.
  rewrite <- (ADD2S 244792725436).
  rewrite (Nat.div_mod_eq 244792725438 1048576) at 1.
  rewrite D78ssbzX, M78ssbzX.
  rewrite (Nat.div_mod_eq 244792725436 1048576).
  rewrite D78ssbzY, M78ssbzY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssbz).
  reflexivity.
Qed.
Lemma REP78bz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 244792725436 ++ w
  = (1, 1) :: repeat (1, 2) 244792725438 ++ w.
Proof. intro w. rewrite NUM78ssbz. reflexivity. Qed.
Lemma NUM78tbz1 : 141622964793 = S (S (S 141622964790)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbz2 : 18488212660 = S 18488212659.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tbz3 : 141622964791 = S 141622964790.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sscaX : 18488212660 = 1048576 * 17631 + 769204.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscaX : 769204 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscaX : 18488212660 / 1048576 = 17631.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscaX E78sscaX). Qed.
Lemma M78sscaX : 18488212660 mod 1048576 = 769204.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscaX E78sscaX). Qed.
Lemma E78sscaY : 18488212658 = 1048576 * 17631 + 769202.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscaY : 769202 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscaY : 18488212658 / 1048576 = 17631.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscaY E78sscaY). Qed.
Lemma M78sscaY : 18488212658 mod 1048576 = 769202.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscaY E78sscaY). Qed.
Lemma E78ssca : 769202 + 2 = 769204.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssca : 18488212660 = S (S 18488212658).
Proof.
  rewrite <- (ADD2S 18488212658).
  rewrite (Nat.div_mod_eq 18488212660 1048576) at 1.
  rewrite D78sscaX, M78sscaX.
  rewrite (Nat.div_mod_eq 18488212658 1048576).
  rewrite D78sscaY, M78sscaY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssca).
  reflexivity.
Qed.
Lemma REP78ca : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18488212658 ++ w
  = (1, 1) :: repeat (1, 2) 18488212660 ++ w.
Proof. intro w. rewrite NUM78ssca. reflexivity. Qed.
Lemma NUM78tca1 : 3368030173 = S (S (S 3368030170)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tca2 : 977604951 = S 977604950.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tca3 : 3368030171 = S 3368030170.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sscbX : 977604951 = 1048576 * 932 + 332119.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscbX : 332119 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscbX : 977604951 / 1048576 = 932.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscbX E78sscbX). Qed.
Lemma M78sscbX : 977604951 mod 1048576 = 332119.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscbX E78sscbX). Qed.
Lemma E78sscbY : 977604949 = 1048576 * 932 + 332117.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscbY : 332117 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscbY : 977604949 / 1048576 = 932.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscbY E78sscbY). Qed.
Lemma M78sscbY : 977604949 mod 1048576 = 332117.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscbY E78sscbY). Qed.
Lemma E78sscb : 332117 + 2 = 332119.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sscb : 977604951 = S (S 977604949).
Proof.
  rewrite <- (ADD2S 977604949).
  rewrite (Nat.div_mod_eq 977604951 1048576) at 1.
  rewrite D78sscbX, M78sscbX.
  rewrite (Nat.div_mod_eq 977604949 1048576).
  rewrite D78sscbY, M78sscbY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sscb).
  reflexivity.
Qed.
Lemma REP78cb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 977604949 ++ w
  = (1, 1) :: repeat (1, 2) 977604951 ++ w.
Proof. intro w. rewrite NUM78sscb. reflexivity. Qed.
Lemma NUM78tcb1 : 704913123 = S (S (S 704913120)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcb2 : 129539661 = S 129539660.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcb3 : 704913121 = S 704913120.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssccX : 129539661 = 1048576 * 123 + 564813.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssccX : 564813 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssccX : 129539661 / 1048576 = 123.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssccX E78ssccX). Qed.
Lemma M78ssccX : 129539661 mod 1048576 = 564813.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssccX E78ssccX). Qed.
Lemma E78ssccY : 129539659 = 1048576 * 123 + 564811.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssccY : 564811 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssccY : 129539659 / 1048576 = 123.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssccY E78ssccY). Qed.
Lemma M78ssccY : 129539659 mod 1048576 = 564811.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssccY E78ssccY). Qed.
Lemma E78sscc : 564811 + 2 = 564813.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sscc : 129539661 = S (S 129539659).
Proof.
  rewrite <- (ADD2S 129539659).
  rewrite (Nat.div_mod_eq 129539661 1048576) at 1.
  rewrite D78ssccX, M78ssccX.
  rewrite (Nat.div_mod_eq 129539659 1048576).
  rewrite D78ssccY, M78ssccY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sscc).
  reflexivity.
Qed.
Lemma REP78cc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 129539659 ++ w
  = (1, 1) :: repeat (1, 2) 129539661 ++ w.
Proof. intro w. rewrite NUM78sscc. reflexivity. Qed.
Lemma NUM78tcc1 : 81601924 = S (S (S 81601921)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcc2 : 9331663 = S 9331662.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcc3 : 81601922 = S 81601921.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscd : 9331663 = S (S 9331661).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9331661 ++ w
  = (1, 1) :: repeat (1, 2) 9331663 ++ w.
Proof. intro w. rewrite NUM78sscd. reflexivity. Qed.
Lemma NUM78tcd1 : 5545798 = S (S (S 5545795)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcd2 : 959885 = S 959884.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcd3 : 5545796 = S 5545795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssce : 959885 = S (S 959883).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ce : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 959883 ++ w
  = (1, 1) :: repeat (1, 2) 959885 ++ w.
Proof. intro w. rewrite NUM78ssce. reflexivity. Qed.
Lemma NUM78tce1 : 153388 = S (S (S 153385)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tce2 : 18431 = S 18430.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tce3 : 153386 = S 153385.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscf : 18663330 = S (S 18663328).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18663328 ++ w
  = (1, 1) :: repeat (1, 2) 18663330 ++ w.
Proof. intro w. rewrite NUM78sscf. reflexivity. Qed.
Lemma NUM78tcf1 : 12957688 = S (S (S 12957685)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcf2 : 1919773 = S 1919772.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcf3 : 12957686 = S 12957685.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscg : 1919773 = S (S 1919771).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1919771 ++ w
  = (1, 1) :: repeat (1, 2) 1919773 ++ w.
Proof. intro w. rewrite NUM78sscg. reflexivity. Qed.
Lemma NUM78tcg1 : 1002570 = S (S (S 1002567)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcg2 : 76435 = S 76434.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcg3 : 1002568 = S 1002567.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssch : 3839550 = S (S 3839548).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ch : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3839548 ++ w
  = (1, 1) :: repeat (1, 2) 3839550 ++ w.
Proof. intro w. rewrite NUM78ssch. reflexivity. Qed.
Lemma NUM78tch1 : 2463720 = S (S (S 2463717)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tch2 : 305751 = S 305750.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tch3 : 2463718 = S 2463717.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssci : 305751 = S (S 305749).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ci : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 305749 ++ w
  = (1, 1) :: repeat (1, 2) 305751 ++ w.
Proof. intro w. rewrite NUM78ssci. reflexivity. Qed.
Lemma NUM78tci1 : 189695 = S (S (S 189692)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tci2 : 56331 = S 56330.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tci3 : 189693 = S 189692.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscj : 688536 = S (S 688534).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 688534 ++ w
  = (1, 1) :: repeat (1, 2) 688536 ++ w.
Proof. intro w. rewrite NUM78sscj. reflexivity. Qed.
Lemma NUM78tcj1 : 425605 = S (S (S 425602)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcj2 : 75625 = S 75624.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcj3 : 425603 = S 425602.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssckX : 38389245592 = 1048576 * 36610 + 878232.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssckX : 878232 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssckX : 38389245592 / 1048576 = 36610.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssckX E78ssckX). Qed.
Lemma M78ssckX : 38389245592 mod 1048576 = 878232.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssckX E78ssckX). Qed.
Lemma E78ssckY : 38389245590 = 1048576 * 36610 + 878230.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssckY : 878230 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssckY : 38389245590 / 1048576 = 36610.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssckY E78ssckY). Qed.
Lemma M78ssckY : 38389245590 mod 1048576 = 878230.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssckY E78ssckY). Qed.
Lemma E78ssck : 878230 + 2 = 878232.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssck : 38389245592 = S (S 38389245590).
Proof.
  rewrite <- (ADD2S 38389245590).
  rewrite (Nat.div_mod_eq 38389245592 1048576) at 1.
  rewrite D78ssckX, M78ssckX.
  rewrite (Nat.div_mod_eq 38389245590 1048576).
  rewrite D78ssckY, M78ssckY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssck).
  reflexivity.
Qed.
Lemma REP78ck : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 38389245590 ++ w
  = (1, 1) :: repeat (1, 2) 38389245592 ++ w.
Proof. intro w. rewrite NUM78ssck. reflexivity. Qed.
Lemma NUM78tck1 : 20889256364 = S (S (S 20889256361)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tck2 : 1236684277 = S 1236684276.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tck3 : 20889256362 = S 20889256361.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssclX : 1236684277 = 1048576 * 1179 + 413173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssclX : 413173 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssclX : 1236684277 / 1048576 = 1179.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssclX E78ssclX). Qed.
Lemma M78ssclX : 1236684277 mod 1048576 = 413173.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssclX E78ssclX). Qed.
Lemma E78ssclY : 1236684275 = 1048576 * 1179 + 413171.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssclY : 413171 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssclY : 1236684275 / 1048576 = 1179.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssclY E78ssclY). Qed.
Lemma M78ssclY : 1236684275 mod 1048576 = 413171.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssclY E78ssclY). Qed.
Lemma E78sscl : 413171 + 2 = 413173.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sscl : 1236684277 = S (S 1236684275).
Proof.
  rewrite <- (ADD2S 1236684275).
  rewrite (Nat.div_mod_eq 1236684277 1048576) at 1.
  rewrite D78ssclX, M78ssclX.
  rewrite (Nat.div_mod_eq 1236684275 1048576).
  rewrite D78ssclY, M78ssclY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sscl).
  reflexivity.
Qed.
Lemma REP78cl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1236684275 ++ w
  = (1, 1) :: repeat (1, 2) 1236684277 ++ w.
Proof. intro w. rewrite NUM78sscl. reflexivity. Qed.
Lemma NUM78tcl1 : 155151594 = S (S (S 155151591)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcl2 : 37326663 = S 37326662.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcl3 : 155151592 = S 155151591.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscm : 37326663 = S (S 37326661).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 37326661 ++ w
  = (1, 1) :: repeat (1, 2) 37326663 ++ w.
Proof. intro w. rewrite NUM78sscm. reflexivity. Qed.
Lemma NUM78tcm1 : 20102367 = S (S (S 20102364)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcm2 : 7679103 = S 7679102.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcm3 : 20102365 = S 20102364.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscn : 7679103 = S (S 7679101).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7679101 ++ w
  = (1, 1) :: repeat (1, 2) 7679103 ++ w.
Proof. intro w. rewrite NUM78sscn. reflexivity. Qed.
Lemma NUM78tcn1 : 4314691 = S (S (S 4314688)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcn2 : 1651427 = S 1651426.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcn3 : 4314689 = S 4314688.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssco : 1651427 = S (S 1651425).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78co : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1651425 ++ w
  = (1, 1) :: repeat (1, 2) 1651427 ++ w.
Proof. intro w. rewrite NUM78ssco. reflexivity. Qed.
Lemma NUM78tco1 : 839790 = S (S (S 839787)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tco2 : 80508 = S 80507.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tco3 : 839788 = S 839787.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sscpX : 2473368558 = 1048576 * 2358 + 826350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscpX : 826350 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscpX : 2473368558 / 1048576 = 2358.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscpX E78sscpX). Qed.
Lemma M78sscpX : 2473368558 mod 1048576 = 826350.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscpX E78sscpX). Qed.
Lemma E78sscpY : 2473368556 = 1048576 * 2358 + 826348.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscpY : 826348 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscpY : 2473368556 / 1048576 = 2358.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscpY E78sscpY). Qed.
Lemma M78sscpY : 2473368556 mod 1048576 = 826348.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscpY E78sscpY). Qed.
Lemma E78sscp : 826348 + 2 = 826350.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sscp : 2473368558 = S (S 2473368556).
Proof.
  rewrite <- (ADD2S 2473368556).
  rewrite (Nat.div_mod_eq 2473368558 1048576) at 1.
  rewrite D78sscpX, M78sscpX.
  rewrite (Nat.div_mod_eq 2473368556 1048576).
  rewrite D78sscpY, M78sscpY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sscp).
  reflexivity.
Qed.
Lemma REP78cp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2473368556 ++ w
  = (1, 1) :: repeat (1, 2) 2473368558 ++ w.
Proof. intro w. rewrite NUM78sscp. reflexivity. Qed.
Lemma NUM78tcp1 : 1317182542 = S (S (S 1317182539)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcp2 : 79397487 = S 79397486.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcp3 : 1317182540 = S 1317182539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sscqX : 79397487 = 1048576 * 75 + 754287.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscqX : 754287 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscqX : 79397487 / 1048576 = 75.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscqX E78sscqX). Qed.
Lemma M78sscqX : 79397487 mod 1048576 = 754287.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscqX E78sscqX). Qed.
Lemma E78sscqY : 79397485 = 1048576 * 75 + 754285.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sscqY : 754285 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sscqY : 79397485 / 1048576 = 75.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sscqY E78sscqY). Qed.
Lemma M78sscqY : 79397485 mod 1048576 = 754285.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sscqY E78sscqY). Qed.
Lemma E78sscq : 754285 + 2 = 754287.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sscq : 79397487 = S (S 79397485).
Proof.
  rewrite <- (ADD2S 79397485).
  rewrite (Nat.div_mod_eq 79397487 1048576) at 1.
  rewrite D78sscqX, M78sscqX.
  rewrite (Nat.div_mod_eq 79397485 1048576).
  rewrite D78sscqY, M78sscqY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sscq).
  reflexivity.
Qed.
Lemma REP78cq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 79397485 ++ w
  = (1, 1) :: repeat (1, 2) 79397487 ++ w.
Proof. intro w. rewrite NUM78sscq. reflexivity. Qed.
Lemma NUM78tcq1 : 53696707 = S (S (S 53696704)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcq2 : 10981961 = S 10981960.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcq3 : 53696705 = S 53696704.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscr : 10981961 = S (S 10981959).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10981959 ++ w
  = (1, 1) :: repeat (1, 2) 10981961 ++ w.
Proof. intro w. rewrite NUM78sscr. reflexivity. Qed.
Lemma NUM78tcr1 : 2000604 = S (S (S 2000601)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcr2 : 329595 = S 329594.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcr3 : 2000602 = S 2000601.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscs : 329595 = S (S 329593).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 329593 ++ w
  = (1, 1) :: repeat (1, 2) 329595 ++ w.
Proof. intro w. rewrite NUM78sscs. reflexivity. Qed.
Lemma NUM78tcs1 : 169747 = S (S (S 169744)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcs2 : 39707 = S 39706.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcs3 : 169745 = S 169744.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssctX : 190527760 = 1048576 * 181 + 735504.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssctX : 735504 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssctX : 190527760 / 1048576 = 181.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssctX E78ssctX). Qed.
Lemma M78ssctX : 190527760 mod 1048576 = 735504.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssctX E78ssctX). Qed.
Lemma E78ssctY : 190527758 = 1048576 * 181 + 735502.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssctY : 735502 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssctY : 190527758 / 1048576 = 181.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssctY E78ssctY). Qed.
Lemma M78ssctY : 190527758 mod 1048576 = 735502.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssctY E78ssctY). Qed.
Lemma E78ssct : 735502 + 2 = 735504.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssct : 190527760 = S (S 190527758).
Proof.
  rewrite <- (ADD2S 190527758).
  rewrite (Nat.div_mod_eq 190527760 1048576) at 1.
  rewrite D78ssctX, M78ssctX.
  rewrite (Nat.div_mod_eq 190527758 1048576).
  rewrite D78ssctY, M78ssctY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssct).
  reflexivity.
Qed.
Lemma REP78ct : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 190527758 ++ w
  = (1, 1) :: repeat (1, 2) 190527760 ++ w.
Proof. intro w. rewrite NUM78ssct. reflexivity. Qed.
Lemma NUM78tct1 : 101361413 = S (S (S 101361410)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tct2 : 12323372 = S 12323371.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tct3 : 101361411 = S 101361410.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscu : 12323372 = S (S 12323370).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 12323370 ++ w
  = (1, 1) :: repeat (1, 2) 12323372 ++ w.
Proof. intro w. rewrite NUM78sscu. reflexivity. Qed.
Lemma NUM78tcu1 : 749523 = S (S (S 749520)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcu2 : 424859 = S 424858.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcu3 : 749521 = S 749520.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscv : 25396270 = S (S 25396268).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 25396268 ++ w
  = (1, 1) :: repeat (1, 2) 25396270 ++ w.
Proof. intro w. rewrite NUM78sscv. reflexivity. Qed.
Lemma NUM78tcv1 : 12748231 = S (S (S 12748228)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcv2 : 52581 = S 52580.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcv3 : 12748229 = S 12748228.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscw : 210336 = S (S 210334).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 210334 ++ w
  = (1, 1) :: repeat (1, 2) 210336 ++ w.
Proof. intro w. rewrite NUM78sscw. reflexivity. Qed.
Lemma NUM78tcw1 : 133599 = S (S (S 133596)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcw2 : 19397 = S 19396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcw3 : 133597 = S 133596.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscx : 437880 = S (S 437878).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 437878 ++ w
  = (1, 1) :: repeat (1, 2) 437880 ++ w.
Proof. intro w. rewrite NUM78sscx. reflexivity. Qed.
Lemma NUM78tcx1 : 287936 = S (S (S 287933)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcx2 : 46319 = S 46318.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcx3 : 287934 = S 287933.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscy : 875764 = S (S 875762).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cy : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 875762 ++ w
  = (1, 1) :: repeat (1, 2) 875764 ++ w.
Proof. intro w. rewrite NUM78sscy. reflexivity. Qed.
Lemma NUM78tcy1 : 633175 = S (S (S 633172)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcy2 : 108877 = S 108876.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcy3 : 633173 = S 633172.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sscz : 2166950 = S (S 2166948).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78cz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2166948 ++ w
  = (1, 1) :: repeat (1, 2) 2166950 ++ w.
Proof. intro w. rewrite NUM78sscz. reflexivity. Qed.
Lemma NUM78tcz1 : 1093522 = S (S (S 1093519)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcz2 : 124716 = S 124715.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tcz3 : 1093520 = S 1093519.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssda : 273068 = S (S 273066).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78da : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 273066 ++ w
  = (1, 1) :: repeat (1, 2) 273068 ++ w.
Proof. intro w. rewrite NUM78ssda. reflexivity. Qed.
Lemma NUM78tda1 : 139360 = S (S (S 139357)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tda2 : 2177 = S 2176.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tda3 : 139358 = S 139357.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdbX : 4946737120 = 1048576 * 4717 + 604128.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdbX : 604128 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdbX : 4946737120 / 1048576 = 4717.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdbX E78ssdbX). Qed.
Lemma M78ssdbX : 4946737120 mod 1048576 = 604128.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdbX E78ssdbX). Qed.
Lemma E78ssdbY : 4946737118 = 1048576 * 4717 + 604126.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdbY : 604126 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdbY : 4946737118 / 1048576 = 4717.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdbY E78ssdbY). Qed.
Lemma M78ssdbY : 4946737118 mod 1048576 = 604126.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdbY E78ssdbY). Qed.
Lemma E78ssdb : 604126 + 2 = 604128.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdb : 4946737120 = S (S 4946737118).
Proof.
  rewrite <- (ADD2S 4946737118).
  rewrite (Nat.div_mod_eq 4946737120 1048576) at 1.
  rewrite D78ssdbX, M78ssdbX.
  rewrite (Nat.div_mod_eq 4946737118 1048576).
  rewrite D78ssdbY, M78ssdbY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdb).
  reflexivity.
Qed.
Lemma REP78db : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4946737118 ++ w
  = (1, 1) :: repeat (1, 2) 4946737120 ++ w.
Proof. intro w. rewrite NUM78ssdb. reflexivity. Qed.
Lemma NUM78tdb1 : 3250700601 = S (S (S 3250700598)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdb2 : 406977647 = S 406977646.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdb3 : 3250700599 = S 3250700598.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdcX : 406977647 = 1048576 * 388 + 130159.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdcX : 130159 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdcX : 406977647 / 1048576 = 388.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdcX E78ssdcX). Qed.
Lemma M78ssdcX : 406977647 mod 1048576 = 130159.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdcX E78ssdcX). Qed.
Lemma E78ssdcY : 406977645 = 1048576 * 388 + 130157.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdcY : 130157 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdcY : 406977645 / 1048576 = 388.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdcY E78ssdcY). Qed.
Lemma M78ssdcY : 406977645 mod 1048576 = 130157.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdcY E78ssdcY). Qed.
Lemma E78ssdc : 130157 + 2 = 130159.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdc : 406977647 = S (S 406977645).
Proof.
  rewrite <- (ADD2S 406977645).
  rewrite (Nat.div_mod_eq 406977647 1048576) at 1.
  rewrite D78ssdcX, M78ssdcX.
  rewrite (Nat.div_mod_eq 406977645 1048576).
  rewrite D78ssdcY, M78ssdcY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdc).
  reflexivity.
Qed.
Lemma REP78dc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 406977645 ++ w
  = (1, 1) :: repeat (1, 2) 406977647 ++ w.
Proof. intro w. rewrite NUM78ssdc. reflexivity. Qed.
Lemma NUM78tdc1 : 246371168 = S (S (S 246371165)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdc2 : 29730174 = S 29730173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdc3 : 246371166 = S 246371165.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdd : 29730174 = S (S 29730172).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 29730172 ++ w
  = (1, 1) :: repeat (1, 2) 29730174 ++ w.
Proof. intro w. rewrite NUM78ssdd. reflexivity. Qed.
Lemma NUM78tdd1 : 2464899 = S (S (S 2464896)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdd2 : 546139 = S 546138.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdd3 : 2464897 = S 2464896.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssde : 546139 = S (S 546137).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78de : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 546137 ++ w
  = (1, 1) :: repeat (1, 2) 546139 ++ w.
Proof. intro w. rewrite NUM78ssde. reflexivity. Qed.
Lemma NUM78tde1 : 341589 = S (S (S 341586)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tde2 : 45149 = S 45148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tde3 : 341587 = S 341586.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdfX : 60832970 = 1048576 * 58 + 15562.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdfX : 15562 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdfX : 60832970 / 1048576 = 58.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdfX E78ssdfX). Qed.
Lemma M78ssdfX : 60832970 mod 1048576 = 15562.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdfX E78ssdfX). Qed.
Lemma E78ssdfY : 60832968 = 1048576 * 58 + 15560.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdfY : 15560 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdfY : 60832968 / 1048576 = 58.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdfY E78ssdfY). Qed.
Lemma M78ssdfY : 60832968 mod 1048576 = 15560.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdfY E78ssdfY). Qed.
Lemma E78ssdf : 15560 + 2 = 15562.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdf : 60832970 = S (S 60832968).
Proof.
  rewrite <- (ADD2S 60832968).
  rewrite (Nat.div_mod_eq 60832970 1048576) at 1.
  rewrite D78ssdfX, M78ssdfX.
  rewrite (Nat.div_mod_eq 60832968 1048576).
  rewrite D78ssdfY, M78ssdfY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdf).
  reflexivity.
Qed.
Lemma REP78df : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 60832968 ++ w
  = (1, 1) :: repeat (1, 2) 60832970 ++ w.
Proof. intro w. rewrite NUM78ssdf. reflexivity. Qed.
Lemma NUM78tdf1 : 30893138 = S (S (S 30893135)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdf2 : 726747 = S 726746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdf3 : 30893136 = S 30893135.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdg : 726747 = S (S 726745).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 726745 ++ w
  = (1, 1) :: repeat (1, 2) 726747 ++ w.
Proof. intro w. rewrite NUM78ssdg. reflexivity. Qed.
Lemma NUM78tdg1 : 117323 = S (S (S 117320)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdg2 : 26149 = S 26148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdg3 : 117321 = S 117320.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdh : 1518520 = S (S 1518518).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1518518 ++ w
  = (1, 1) :: repeat (1, 2) 1518520 ++ w.
Proof. intro w. rewrite NUM78ssdh. reflexivity. Qed.
Lemma NUM78tdh1 : 790051 = S (S (S 790048)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdh2 : 32199 = S 32198.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdh3 : 790049 = S 790048.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdi : 3345534 = S (S 3345532).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78di : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3345532 ++ w
  = (1, 1) :: repeat (1, 2) 3345534 ++ w.
Proof. intro w. rewrite NUM78ssdi. reflexivity. Qed.
Lemma NUM78tdi1 : 1806872 = S (S (S 1806869)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdi2 : 178287 = S 178286.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdi3 : 1806870 = S 1806869.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdj : 178287 = S (S 178285).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 178285 ++ w
  = (1, 1) :: repeat (1, 2) 178287 ++ w.
Proof. intro w. rewrite NUM78ssdj. reflexivity. Qed.
Lemma NUM78tdj1 : 28531 = S (S (S 28528)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdj2 : 18223 = S 18222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdj3 : 28529 = S 28528.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdk : 385108 = S (S 385106).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 385106 ++ w
  = (1, 1) :: repeat (1, 2) 385108 ++ w.
Proof. intro w. rewrite NUM78ssdk. reflexivity. Qed.
Lemma NUM78tdk1 : 196510 = S (S (S 196507)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdk2 : 2063 = S 2062.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdk3 : 196508 = S 196507.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdl : 6691072 = S (S 6691070).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6691070 ++ w
  = (1, 1) :: repeat (1, 2) 6691072 ++ w.
Proof. intro w. rewrite NUM78ssdl. reflexivity. Qed.
Lemma NUM78tdl1 : 4025611 = S (S (S 4025608)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdl2 : 770219 = S 770218.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdl3 : 4025609 = S 4025608.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdm : 770219 = S (S 770217).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 770217 ++ w
  = (1, 1) :: repeat (1, 2) 770219 ++ w.
Proof. intro w. rewrite NUM78ssdm. reflexivity. Qed.
Lemma NUM78tdm1 : 413017 = S (S (S 413014)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdm2 : 92451 = S 92450.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdm3 : 413015 = S 413014.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdnX : 813955298 = 1048576 * 776 + 260322.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdnX : 260322 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdnX : 813955298 / 1048576 = 776.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdnX E78ssdnX). Qed.
Lemma M78ssdnX : 813955298 mod 1048576 = 260322.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdnX E78ssdnX). Qed.
Lemma E78ssdnY : 813955296 = 1048576 * 776 + 260320.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdnY : 260320 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdnY : 813955296 / 1048576 = 776.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdnY E78ssdnY). Qed.
Lemma M78ssdnY : 813955296 mod 1048576 = 260320.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdnY E78ssdnY). Qed.
Lemma E78ssdn : 260320 + 2 = 260322.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdn : 813955298 = S (S 813955296).
Proof.
  rewrite <- (ADD2S 813955296).
  rewrite (Nat.div_mod_eq 813955298 1048576) at 1.
  rewrite D78ssdnX, M78ssdnX.
  rewrite (Nat.div_mod_eq 813955296 1048576).
  rewrite D78ssdnY, M78ssdnY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdn).
  reflexivity.
Qed.
Lemma REP78dn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 813955296 ++ w
  = (1, 1) :: repeat (1, 2) 813955298 ++ w.
Proof. intro w. rewrite NUM78ssdn. reflexivity. Qed.
Lemma NUM78tdn1 : 472222522 = S (S (S 472222519)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdn2 : 121665943 = S 121665942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdn3 : 472222520 = S 472222519.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdoX : 121665943 = 1048576 * 116 + 31127.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdoX : 31127 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdoX : 121665943 / 1048576 = 116.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdoX E78ssdoX). Qed.
Lemma M78ssdoX : 121665943 mod 1048576 = 31127.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdoX E78ssdoX). Qed.
Lemma E78ssdoY : 121665941 = 1048576 * 116 + 31125.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdoY : 31125 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdoY : 121665941 / 1048576 = 116.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdoY E78ssdoY). Qed.
Lemma M78ssdoY : 121665941 mod 1048576 = 31125.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdoY E78ssdoY). Qed.
Lemma E78ssdo : 31125 + 2 = 31127.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdo : 121665943 = S (S 121665941).
Proof.
  rewrite <- (ADD2S 121665941).
  rewrite (Nat.div_mod_eq 121665943 1048576) at 1.
  rewrite D78ssdoX, M78ssdoX.
  rewrite (Nat.div_mod_eq 121665941 1048576).
  rewrite D78ssdoY, M78ssdoY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdo).
  reflexivity.
Qed.
Lemma REP78do : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 121665941 ++ w
  = (1, 1) :: repeat (1, 2) 121665943 ++ w.
Proof. intro w. rewrite NUM78ssdo. reflexivity. Qed.
Lemma NUM78tdo1 : 67162353 = S (S (S 67162350)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdo2 : 15867317 = S 15867316.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdo3 : 67162351 = S 67162350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdp : 15867317 = S (S 15867315).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 15867315 ++ w
  = (1, 1) :: repeat (1, 2) 15867317 ++ w.
Proof. intro w. rewrite NUM78ssdp. reflexivity. Qed.
Lemma NUM78tdp1 : 8459626 = S (S (S 8459623)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdp2 : 958427 = S 958426.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdp3 : 8459624 = S 8459623.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdq : 958427 = S (S 958425).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 958425 ++ w
  = (1, 1) :: repeat (1, 2) 958427 ++ w.
Proof. intro w. rewrite NUM78ssdq. reflexivity. Qed.
Lemma NUM78tdq1 : 137045 = S (S (S 137042)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdq2 : 27136 = S 27135.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdq3 : 137043 = S 137042.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdr : 1999628 = S (S 1999626).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1999626 ++ w
  = (1, 1) :: repeat (1, 2) 1999628 ++ w.
Proof. intro w. rewrite NUM78ssdr. reflexivity. Qed.
Lemma NUM78tdr1 : 1013629 = S (S (S 1013626)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdr2 : 29706 = S 29705.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdr3 : 1013627 = S 1013626.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssds : 256920 = S (S 256918).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ds : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 256918 ++ w
  = (1, 1) :: repeat (1, 2) 256920 ++ w.
Proof. intro w. rewrite NUM78ssds. reflexivity. Qed.
Lemma NUM78tds1 : 151051 = S (S (S 151048)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tds2 : 32723 = S 32722.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tds3 : 151049 = S 151048.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdtX : 517453499164 = 1048576 * 493482 + 117532.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdtX : 117532 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdtX : 517453499164 / 1048576 = 493482.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdtX E78ssdtX). Qed.
Lemma M78ssdtX : 517453499164 mod 1048576 = 117532.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdtX E78ssdtX). Qed.
Lemma E78ssdtY : 517453499162 = 1048576 * 493482 + 117530.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdtY : 117530 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdtY : 517453499162 / 1048576 = 493482.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdtY E78ssdtY). Qed.
Lemma M78ssdtY : 517453499162 mod 1048576 = 117530.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdtY E78ssdtY). Qed.
Lemma E78ssdt : 117530 + 2 = 117532.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdt : 517453499164 = S (S 517453499162).
Proof.
  rewrite <- (ADD2S 517453499162).
  rewrite (Nat.div_mod_eq 517453499164 1048576) at 1.
  rewrite D78ssdtX, M78ssdtX.
  rewrite (Nat.div_mod_eq 517453499162 1048576).
  rewrite D78ssdtY, M78ssdtY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdt).
  reflexivity.
Qed.
Lemma REP78dt : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 517453499162 ++ w
  = (1, 1) :: repeat (1, 2) 517453499164 ++ w.
Proof. intro w. rewrite NUM78ssdt. reflexivity. Qed.
Lemma NUM78tdt1 : 321571216626 = S (S (S 321571216623)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdt2 : 41964922039 = S 41964922038.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdt3 : 321571216624 = S 321571216623.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssduX : 41964922039 = 1048576 * 40020 + 910519.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssduX : 910519 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssduX : 41964922039 / 1048576 = 40020.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssduX E78ssduX). Qed.
Lemma M78ssduX : 41964922039 mod 1048576 = 910519.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssduX E78ssduX). Qed.
Lemma E78ssduY : 41964922037 = 1048576 * 40020 + 910517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssduY : 910517 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssduY : 41964922037 / 1048576 = 40020.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssduY E78ssduY). Qed.
Lemma M78ssduY : 41964922037 mod 1048576 = 910517.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssduY E78ssduY). Qed.
Lemma E78ssdu : 910517 + 2 = 910519.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdu : 41964922039 = S (S 41964922037).
Proof.
  rewrite <- (ADD2S 41964922037).
  rewrite (Nat.div_mod_eq 41964922039 1048576) at 1.
  rewrite D78ssduX, M78ssduX.
  rewrite (Nat.div_mod_eq 41964922037 1048576).
  rewrite D78ssduY, M78ssduY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdu).
  reflexivity.
Qed.
Lemma REP78du : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 41964922037 ++ w
  = (1, 1) :: repeat (1, 2) 41964922039 ++ w.
Proof. intro w. rewrite NUM78ssdu. reflexivity. Qed.
Lemma NUM78tdu1 : 10702308949 = S (S (S 10702308946)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdu2 : 6574647720 = S 6574647719.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdu3 : 10702308947 = S 10702308946.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdvX : 94632153030 = 1048576 * 90248 + 266182.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdvX : 266182 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdvX : 94632153030 / 1048576 = 90248.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdvX E78ssdvX). Qed.
Lemma M78ssdvX : 94632153030 mod 1048576 = 266182.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdvX E78ssdvX). Qed.
Lemma E78ssdvY : 94632153028 = 1048576 * 90248 + 266180.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdvY : 266180 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdvY : 94632153028 / 1048576 = 90248.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdvY E78ssdvY). Qed.
Lemma M78ssdvY : 94632153028 mod 1048576 = 266180.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdvY E78ssdvY). Qed.
Lemma E78ssdv : 266180 + 2 = 266182.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdv : 94632153030 = S (S 94632153028).
Proof.
  rewrite <- (ADD2S 94632153028).
  rewrite (Nat.div_mod_eq 94632153030 1048576) at 1.
  rewrite D78ssdvX, M78ssdvX.
  rewrite (Nat.div_mod_eq 94632153028 1048576).
  rewrite D78ssdvY, M78ssdvY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdv).
  reflexivity.
Qed.
Lemma REP78dv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 94632153028 ++ w
  = (1, 1) :: repeat (1, 2) 94632153030 ++ w.
Proof. intro w. rewrite NUM78ssdv. reflexivity. Qed.
Lemma NUM78tdv1 : 48539569759 = S (S (S 48539569756)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdv2 : 1042845931 = S 1042845930.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdv3 : 48539569757 = S 48539569756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdwX : 1042845931 = 1048576 * 994 + 561387.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdwX : 561387 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdwX : 1042845931 / 1048576 = 994.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdwX E78ssdwX). Qed.
Lemma M78ssdwX : 1042845931 mod 1048576 = 561387.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdwX E78ssdwX). Qed.
Lemma E78ssdwY : 1042845929 = 1048576 * 994 + 561385.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdwY : 561385 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdwY : 1042845929 / 1048576 = 994.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdwY E78ssdwY). Qed.
Lemma M78ssdwY : 1042845929 mod 1048576 = 561385.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdwY E78ssdwY). Qed.
Lemma E78ssdw : 561385 + 2 = 561387.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdw : 1042845931 = S (S 1042845929).
Proof.
  rewrite <- (ADD2S 1042845929).
  rewrite (Nat.div_mod_eq 1042845931 1048576) at 1.
  rewrite D78ssdwX, M78ssdwX.
  rewrite (Nat.div_mod_eq 1042845929 1048576).
  rewrite D78ssdwY, M78ssdwY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdw).
  reflexivity.
Qed.
Lemma REP78dw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1042845929 ++ w
  = (1, 1) :: repeat (1, 2) 1042845931 ++ w.
Proof. intro w. rewrite NUM78ssdw. reflexivity. Qed.
Lemma NUM78tdw1 : 278759605 = S (S (S 278759602)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdw2 : 153400581 = S 153400580.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdw3 : 278759603 = S 278759602.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdxX : 2364451470 = 1048576 * 2254 + 961166.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdxX : 961166 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdxX : 2364451470 / 1048576 = 2254.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdxX E78ssdxX). Qed.
Lemma M78ssdxX : 2364451470 mod 1048576 = 961166.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdxX E78ssdxX). Qed.
Lemma E78ssdxY : 2364451468 = 1048576 * 2254 + 961164.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdxY : 961164 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdxY : 2364451468 / 1048576 = 2254.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdxY E78ssdxY). Qed.
Lemma M78ssdxY : 2364451468 mod 1048576 = 961164.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdxY E78ssdxY). Qed.
Lemma E78ssdx : 961164 + 2 = 961166.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdx : 2364451470 = S (S 2364451468).
Proof.
  rewrite <- (ADD2S 2364451468).
  rewrite (Nat.div_mod_eq 2364451470 1048576) at 1.
  rewrite D78ssdxX, M78ssdxX.
  rewrite (Nat.div_mod_eq 2364451468 1048576).
  rewrite D78ssdxY, M78ssdxY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdx).
  reflexivity.
Qed.
Lemma REP78dx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2364451468 ++ w
  = (1, 1) :: repeat (1, 2) 2364451470 ++ w.
Proof. intro w. rewrite NUM78ssdx. reflexivity. Qed.
Lemma NUM78tdx1 : 1196246512 = S (S (S 1196246509)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdx2 : 18410828 = S 18410827.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdx3 : 1196246510 = S 1196246509.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssdy : 18410828 = S (S 18410826).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78dy : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18410826 ++ w
  = (1, 1) :: repeat (1, 2) 18410828 ++ w.
Proof. intro w. rewrite NUM78ssdy. reflexivity. Qed.
Lemma NUM78tdy1 : 4063879 = S (S (S 4063876)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdy2 : 2599074 = S 2599073.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdy3 : 4063877 = S 4063876.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssdzX : 40885538 = 1048576 * 38 + 1039650.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdzX : 1039650 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdzX : 40885538 / 1048576 = 38.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdzX E78ssdzX). Qed.
Lemma M78ssdzX : 40885538 mod 1048576 = 1039650.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdzX E78ssdzX). Qed.
Lemma E78ssdzY : 40885536 = 1048576 * 38 + 1039648.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssdzY : 1039648 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssdzY : 40885536 / 1048576 = 38.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssdzY E78ssdzY). Qed.
Lemma M78ssdzY : 40885536 mod 1048576 = 1039648.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssdzY E78ssdzY). Qed.
Lemma E78ssdz : 1039648 + 2 = 1039650.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssdz : 40885538 = S (S 40885536).
Proof.
  rewrite <- (ADD2S 40885536).
  rewrite (Nat.div_mod_eq 40885538 1048576) at 1.
  rewrite D78ssdzX, M78ssdzX.
  rewrite (Nat.div_mod_eq 40885536 1048576).
  rewrite D78ssdzY, M78ssdzY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssdz).
  reflexivity.
Qed.
Lemma REP78dz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 40885536 ++ w
  = (1, 1) :: repeat (1, 2) 40885538 ++ w.
Proof. intro w. rewrite NUM78ssdz. reflexivity. Qed.
Lemma NUM78tdz1 : 21009902 = S (S (S 21009899)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdz2 : 329524 = S 329523.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tdz3 : 21009900 = S 21009899.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssea : 329524 = S (S 329522).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ea : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 329522 ++ w
  = (1, 1) :: repeat (1, 2) 329524 ++ w.
Proof. intro w. rewrite NUM78ssea. reflexivity. Qed.
Lemma NUM78tea1 : 42693 = S (S (S 42690)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tea2 : 6925 = S 6924.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tea3 : 42691 = S 42690.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sseb : 660182 = S (S 660180).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78eb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 660180 ++ w
  = (1, 1) :: repeat (1, 2) 660182 ++ w.
Proof. intro w. rewrite NUM78sseb. reflexivity. Qed.
Lemma NUM78teb1 : 357236 = S (S (S 357233)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teb2 : 14765 = S 14764.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teb3 : 357234 = S 357233.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssec : 1320368 = S (S 1320366).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ec : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1320366 ++ w
  = (1, 1) :: repeat (1, 2) 1320368 ++ w.
Proof. intro w. rewrite NUM78ssec. reflexivity. Qed.
Lemma NUM78tec1 : 786849 = S (S (S 786846)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tec2 : 145549 = S 145548.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tec3 : 786847 = S 786846.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssed : 3136488 = S (S 3136486).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ed : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3136486 ++ w
  = (1, 1) :: repeat (1, 2) 3136488 ++ w.
Proof. intro w. rewrite NUM78ssed. reflexivity. Qed.
Lemma NUM78ted1 : 1611470 = S (S (S 1611467)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ted2 : 157646 = S 157645.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ted3 : 1611468 = S 1611467.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssee : 369642 = S (S 369640).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ee : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 369640 ++ w
  = (1, 1) :: repeat (1, 2) 369642 ++ w.
Proof. intro w. rewrite NUM78ssee. reflexivity. Qed.
Lemma NUM78tee1 : 189541 = S (S (S 189538)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tee2 : 4987 = S 4986.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tee3 : 189539 = S 189538.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssefX : 81771080 = 1048576 * 77 + 1030728.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssefX : 1030728 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssefX : 81771080 / 1048576 = 77.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssefX E78ssefX). Qed.
Lemma M78ssefX : 81771080 mod 1048576 = 1030728.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssefX E78ssefX). Qed.
Lemma E78ssefY : 81771078 = 1048576 * 77 + 1030726.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssefY : 1030726 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssefY : 81771078 / 1048576 = 77.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssefY E78ssefY). Qed.
Lemma M78ssefY : 81771078 mod 1048576 = 1030726.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssefY E78ssefY). Qed.
Lemma E78ssef : 1030726 + 2 = 1030728.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssef : 81771080 = S (S 81771078).
Proof.
  rewrite <- (ADD2S 81771078).
  rewrite (Nat.div_mod_eq 81771080 1048576) at 1.
  rewrite D78ssefX, M78ssefX.
  rewrite (Nat.div_mod_eq 81771078 1048576).
  rewrite D78ssefY, M78ssefY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssef).
  reflexivity.
Qed.
Lemma REP78ef : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 81771078 ++ w
  = (1, 1) :: repeat (1, 2) 81771080 ++ w.
Proof. intro w. rewrite NUM78ssef. reflexivity. Qed.
Lemma NUM78tef1 : 51002307 = S (S (S 51002304)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tef2 : 6272979 = S 6272978.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tef3 : 51002305 = S 51002304.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sseg : 6272979 = S (S 6272977).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78eg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6272977 ++ w
  = (1, 1) :: repeat (1, 2) 6272979 ++ w.
Proof. intro w. rewrite NUM78sseg. reflexivity. Qed.
Lemma NUM78teg1 : 3693377 = S (S (S 3693374)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teg2 : 760933 = S 760932.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teg3 : 3693375 = S 3693374.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sseh : 760933 = S (S 760931).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78eh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 760931 ++ w
  = (1, 1) :: repeat (1, 2) 760933 ++ w.
Proof. intro w. rewrite NUM78sseh. reflexivity. Qed.
Lemma NUM78teh1 : 467682 = S (S (S 467679)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teh2 : 53195 = S 53194.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teh3 : 467680 = S 467679.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssei : 14717470 = S (S 14717468).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ei : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 14717468 ++ w
  = (1, 1) :: repeat (1, 2) 14717470 ++ w.
Proof. intro w. rewrite NUM78ssei. reflexivity. Qed.
Lemma NUM78tei1 : 7794849 = S (S (S 7794846)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tei2 : 879796 = S 879795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tei3 : 7794847 = S 7794846.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssej : 879796 = S (S 879794).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ej : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 879794 ++ w
  = (1, 1) :: repeat (1, 2) 879796 ++ w.
Proof. intro w. rewrite NUM78ssej. reflexivity. Qed.
Lemma NUM78tej1 : 242427 = S (S (S 242424)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tej2 : 153819 = S 153818.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tej3 : 242425 = S 242424.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssek : 2002022 = S (S 2002020).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ek : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2002020 ++ w
  = (1, 1) :: repeat (1, 2) 2002022 ++ w.
Proof. intro w. rewrite NUM78ssek. reflexivity. Qed.
Lemma NUM78tek1 : 1033615 = S (S (S 1033612)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tek2 : 19437 = S 19436.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tek3 : 1033613 = S 1033612.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sselX : 172563568 = 1048576 * 164 + 597104.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sselX : 597104 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sselX : 172563568 / 1048576 = 164.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sselX E78sselX). Qed.
Lemma M78sselX : 172563568 mod 1048576 = 597104.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sselX E78sselX). Qed.
Lemma E78sselY : 172563566 = 1048576 * 164 + 597102.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sselY : 597102 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sselY : 172563566 / 1048576 = 164.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sselY E78sselY). Qed.
Lemma M78sselY : 172563566 mod 1048576 = 597102.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sselY E78sselY). Qed.
Lemma E78ssel : 597102 + 2 = 597104.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssel : 172563568 = S (S 172563566).
Proof.
  rewrite <- (ADD2S 172563566).
  rewrite (Nat.div_mod_eq 172563568 1048576) at 1.
  rewrite D78sselX, M78sselX.
  rewrite (Nat.div_mod_eq 172563566 1048576).
  rewrite D78sselY, M78sselY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssel).
  reflexivity.
Qed.
Lemma REP78el : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 172563566 ++ w
  = (1, 1) :: repeat (1, 2) 172563568 ++ w.
Proof. intro w. rewrite NUM78ssel. reflexivity. Qed.
Lemma NUM78tel1 : 113237232 = S (S (S 113237229)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tel2 : 19137562 = S 19137561.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tel3 : 113237230 = S 113237229.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssem : 19137562 = S (S 19137560).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78em : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 19137560 ++ w
  = (1, 1) :: repeat (1, 2) 19137562 ++ w.
Proof. intro w. rewrite NUM78ssem. reflexivity. Qed.
Lemma NUM78tem1 : 2347438 = S (S (S 2347435)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tem2 : 245621 = S 245620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tem3 : 2347436 = S 2347435.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssen : 245621 = S (S 245619).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78en : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 245619 ++ w
  = (1, 1) :: repeat (1, 2) 245621 ++ w.
Proof. intro w. rewrite NUM78ssen. reflexivity. Qed.
Lemma NUM78ten1 : 37979 = S (S (S 37976)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ten2 : 19620 = S 19619.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ten3 : 37977 = S 37976.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sseo : 529224 = S (S 529222).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78eo : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 529222 ++ w
  = (1, 1) :: repeat (1, 2) 529224 ++ w.
Proof. intro w. rewrite NUM78sseo. reflexivity. Qed.
Lemma NUM78teo1 : 265241 = S (S (S 265238)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teo2 : 465 = S 464.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teo3 : 265239 = S 265238.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssepX : 4728902944 = 1048576 * 4509 + 873760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssepX : 873760 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssepX : 4728902944 / 1048576 = 4509.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssepX E78ssepX). Qed.
Lemma M78ssepX : 4728902944 mod 1048576 = 873760.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssepX E78ssepX). Qed.
Lemma E78ssepY : 4728902942 = 1048576 * 4509 + 873758.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssepY : 873758 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssepY : 4728902942 / 1048576 = 4509.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssepY E78ssepY). Qed.
Lemma M78ssepY : 4728902942 mod 1048576 = 873758.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssepY E78ssepY). Qed.
Lemma E78ssep : 873758 + 2 = 873760.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssep : 4728902944 = S (S 4728902942).
Proof.
  rewrite <- (ADD2S 4728902942).
  rewrite (Nat.div_mod_eq 4728902944 1048576) at 1.
  rewrite D78ssepX, M78ssepX.
  rewrite (Nat.div_mod_eq 4728902942 1048576).
  rewrite D78ssepY, M78ssepY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssep).
  reflexivity.
Qed.
Lemma REP78ep : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4728902942 ++ w
  = (1, 1) :: repeat (1, 2) 4728902944 ++ w.
Proof. intro w. rewrite NUM78ssep. reflexivity. Qed.
Lemma NUM78tep1 : 2933435945 = S (S (S 2933435942)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tep2 : 345127139 = S 345127138.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tep3 : 2933435943 = S 2933435942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sseqX : 345127139 = 1048576 * 329 + 145635.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sseqX : 145635 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sseqX : 345127139 / 1048576 = 329.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sseqX E78sseqX). Qed.
Lemma M78sseqX : 345127139 mod 1048576 = 145635.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sseqX E78sseqX). Qed.
Lemma E78sseqY : 345127137 = 1048576 * 329 + 145633.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sseqY : 145633 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sseqY : 345127137 / 1048576 = 329.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sseqY E78sseqY). Qed.
Lemma M78sseqY : 345127137 mod 1048576 = 145633.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sseqY E78sseqY). Qed.
Lemma E78sseq : 145633 + 2 = 145635.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sseq : 345127139 = S (S 345127137).
Proof.
  rewrite <- (ADD2S 345127137).
  rewrite (Nat.div_mod_eq 345127139 1048576) at 1.
  rewrite D78sseqX, M78sseqX.
  rewrite (Nat.div_mod_eq 345127137 1048576).
  rewrite D78sseqY, M78sseqY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sseq).
  reflexivity.
Qed.
Lemma REP78eq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 345127137 ++ w
  = (1, 1) :: repeat (1, 2) 345127139 ++ w.
Proof. intro w. rewrite NUM78sseq. reflexivity. Qed.
Lemma NUM78teq1 : 247525673 = S (S (S 247525670)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teq2 : 38275127 = S 38275126.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teq3 : 247525671 = S 247525670.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sser : 38275127 = S (S 38275125).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78er : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 38275125 ++ w
  = (1, 1) :: repeat (1, 2) 38275127 ++ w.
Proof. intro w. rewrite NUM78sser. reflexivity. Qed.
Lemma NUM78ter1 : 19935305 = S (S (S 19935302)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ter2 : 1175603 = S 1175602.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ter3 : 19935303 = S 19935302.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sses : 1175603 = S (S 1175601).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78es : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1175601 ++ w
  = (1, 1) :: repeat (1, 2) 1175603 ++ w.
Proof. intro w. rewrite NUM78sses. reflexivity. Qed.
Lemma NUM78tes1 : 613680 = S (S (S 613677)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tes2 : 53366 = S 53365.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tes3 : 613678 = S 613677.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sset : 2351210 = S (S 2351208).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78et : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2351208 ++ w
  = (1, 1) :: repeat (1, 2) 2351210 ++ w.
Proof. intro w. rewrite NUM78sset. reflexivity. Qed.
Lemma NUM78tet1 : 1469074 = S (S (S 1469071)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tet2 : 240755 = S 240754.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tet3 : 1469072 = S 1469071.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sseu : 240755 = S (S 240753).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78eu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 240753 ++ w
  = (1, 1) :: repeat (1, 2) 240755 ++ w.
Proof. intro w. rewrite NUM78sseu. reflexivity. Qed.
Lemma NUM78teu1 : 130562 = S (S (S 130559)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teu2 : 12108 = S 12107.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78teu3 : 130560 = S 130559.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssev : 481514 = S (S 481512).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ev : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 481512 ++ w
  = (1, 1) :: repeat (1, 2) 481514 ++ w.
Proof. intro w. rewrite NUM78ssev. reflexivity. Qed.
Lemma NUM78tev1 : 298284 = S (S (S 298281)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tev2 : 48815 = S 48814.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tev3 : 298282 = S 298281.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssew : 4702424 = S (S 4702422).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ew : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4702422 ++ w
  = (1, 1) :: repeat (1, 2) 4702424 ++ w.
Proof. intro w. rewrite NUM78ssew. reflexivity. Qed.
Lemma NUM78tew1 : 2375741 = S (S (S 2375738)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tew2 : 963031 = S 963030.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tew3 : 2375739 = S 2375738.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssex : 963031 = S (S 963029).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ex : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 963029 ++ w
  = (1, 1) :: repeat (1, 2) 963031 ++ w.
Proof. intro w. rewrite NUM78ssex. reflexivity. Qed.
Lemma NUM78tex1 : 682165 = S (S (S 682162)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tex2 : 106099 = S 106098.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tex3 : 682163 = S 682162.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssey : 219858 = S (S 219856).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ey : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 219856 ++ w
  = (1, 1) :: repeat (1, 2) 219858 ++ w.
Proof. intro w. rewrite NUM78ssey. reflexivity. Qed.
Lemma NUM78tey1 : 149987 = S (S (S 149984)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tey2 : 24082 = S 24081.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tey3 : 149985 = S 149984.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssezX : 80027082 = 1048576 * 76 + 335306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssezX : 335306 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssezX : 80027082 / 1048576 = 76.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssezX E78ssezX). Qed.
Lemma M78ssezX : 80027082 mod 1048576 = 335306.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssezX E78ssezX). Qed.
Lemma E78ssezY : 80027080 = 1048576 * 76 + 335304.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssezY : 335304 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssezY : 80027080 / 1048576 = 76.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssezY E78ssezY). Qed.
Lemma M78ssezY : 80027080 mod 1048576 = 335304.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssezY E78ssezY). Qed.
Lemma E78ssez : 335304 + 2 = 335306.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssez : 80027082 = S (S 80027080).
Proof.
  rewrite <- (ADD2S 80027080).
  rewrite (Nat.div_mod_eq 80027082 1048576) at 1.
  rewrite D78ssezX, M78ssezX.
  rewrite (Nat.div_mod_eq 80027080 1048576).
  rewrite D78ssezY, M78ssezY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssez).
  reflexivity.
Qed.
Lemma REP78ez : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 80027080 ++ w
  = (1, 1) :: repeat (1, 2) 80027082 ++ w.
Proof. intro w. rewrite NUM78ssez. reflexivity. Qed.
Lemma NUM78tez1 : 48129655 = S (S (S 48129652)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tez2 : 6658736 = S 6658735.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tez3 : 48129653 = S 48129652.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfa : 6658736 = S (S 6658734).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6658734 ++ w
  = (1, 1) :: repeat (1, 2) 6658736 ++ w.
Proof. intro w. rewrite NUM78ssfa. reflexivity. Qed.
Lemma NUM78tfa1 : 1408233 = S (S (S 1408230)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfa2 : 320488 = S 320487.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfa3 : 1408231 = S 1408230.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfb : 320488 = S (S 320486).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 320486 ++ w
  = (1, 1) :: repeat (1, 2) 320488 ++ w.
Proof. intro w. rewrite NUM78ssfb. reflexivity. Qed.
Lemma NUM78tfb1 : 60056 = S (S (S 60053)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfb2 : 6607 = S 6606.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfb3 : 60054 = S 60053.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfc : 14084730 = S (S 14084728).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 14084728 ++ w
  = (1, 1) :: repeat (1, 2) 14084730 ++ w.
Proof. intro w. rewrite NUM78ssfc. reflexivity. Qed.
Lemma NUM78tfc1 : 7299716 = S (S (S 7299713)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfc2 : 336517 = S 336516.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfc3 : 7299714 = S 7299713.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfd : 336517 = S (S 336515).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 336515 ++ w
  = (1, 1) :: repeat (1, 2) 336517 ++ w.
Proof. intro w. rewrite NUM78ssfd. reflexivity. Qed.
Lemma NUM78tfd1 : 30811 = S (S (S 30808)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfd2 : 18587 = S 18586.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfd3 : 30809 = S 30808.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfe : 703848 = S (S 703846).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fe : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 703846 ++ w
  = (1, 1) :: repeat (1, 2) 703848 ++ w.
Proof. intro w. rewrite NUM78ssfe. reflexivity. Qed.
Lemma NUM78tfe1 : 355104 = S (S (S 355101)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfe2 : 3059 = S 3058.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfe3 : 355102 = S 355101.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssff : 1407700 = S (S 1407698).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ff : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1407698 ++ w
  = (1, 1) :: repeat (1, 2) 1407700 ++ w.
Proof. intro w. rewrite NUM78ssff. reflexivity. Qed.
Lemma NUM78tff1 : 859043 = S (S (S 859040)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tff2 : 129593 = S 129592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tff3 : 859041 = S 859040.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfg : 259190 = S (S 259188).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 259188 ++ w
  = (1, 1) :: repeat (1, 2) 259190 ++ w.
Proof. intro w. rewrite NUM78ssfg. reflexivity. Qed.
Lemma NUM78tfg1 : 148484 = S (S (S 148481)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfg2 : 36291 = S 36290.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfg3 : 148482 = S 148481.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssfhX : 701175532 = 1048576 * 668 + 726764.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfhX : 726764 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfhX : 701175532 / 1048576 = 668.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfhX E78ssfhX). Qed.
Lemma M78ssfhX : 701175532 mod 1048576 = 726764.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfhX E78ssfhX). Qed.
Lemma E78ssfhY : 701175530 = 1048576 * 668 + 726762.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfhY : 726762 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfhY : 701175530 / 1048576 = 668.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfhY E78ssfhY). Qed.
Lemma M78ssfhY : 701175530 mod 1048576 = 726762.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfhY E78ssfhY). Qed.
Lemma E78ssfh : 726762 + 2 = 726764.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssfh : 701175532 = S (S 701175530).
Proof.
  rewrite <- (ADD2S 701175530).
  rewrite (Nat.div_mod_eq 701175532 1048576) at 1.
  rewrite D78ssfhX, M78ssfhX.
  rewrite (Nat.div_mod_eq 701175530 1048576).
  rewrite D78ssfhY, M78ssfhY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssfh).
  reflexivity.
Qed.
Lemma REP78fh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 701175530 ++ w
  = (1, 1) :: repeat (1, 2) 701175532 ++ w.
Proof. intro w. rewrite NUM78ssfh. reflexivity. Qed.
Lemma NUM78tfh1 : 511824025 = S (S (S 511824022)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfh2 : 108196546 = S 108196545.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfh3 : 511824023 = S 511824022.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssfiX : 108196546 = 1048576 * 103 + 193218.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfiX : 193218 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfiX : 108196546 / 1048576 = 103.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfiX E78ssfiX). Qed.
Lemma M78ssfiX : 108196546 mod 1048576 = 193218.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfiX E78ssfiX). Qed.
Lemma E78ssfiY : 108196544 = 1048576 * 103 + 193216.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfiY : 193216 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfiY : 108196544 / 1048576 = 103.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfiY E78ssfiY). Qed.
Lemma M78ssfiY : 108196544 mod 1048576 = 193216.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfiY E78ssfiY). Qed.
Lemma E78ssfi : 193216 + 2 = 193218.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssfi : 108196546 = S (S 108196544).
Proof.
  rewrite <- (ADD2S 108196544).
  rewrite (Nat.div_mod_eq 108196546 1048576) at 1.
  rewrite D78ssfiX, M78ssfiX.
  rewrite (Nat.div_mod_eq 108196544 1048576).
  rewrite D78ssfiY, M78ssfiY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssfi).
  reflexivity.
Qed.
Lemma REP78fi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 108196544 ++ w
  = (1, 1) :: repeat (1, 2) 108196546 ++ w.
Proof. intro w. rewrite NUM78ssfi. reflexivity. Qed.
Lemma NUM78tfi1 : 16488309 = S (S (S 16488306)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfi2 : 2896875 = S 2896874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfi3 : 16488307 = S 16488306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfj : 2896875 = S (S 2896873).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2896873 ++ w
  = (1, 1) :: repeat (1, 2) 2896875 ++ w.
Proof. intro w. rewrite NUM78ssfj. reflexivity. Qed.
Lemma NUM78tfj1 : 1926084 = S (S (S 1926081)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfj2 : 335089 = S 335088.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfj3 : 1926082 = S 1926081.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfk : 335089 = S (S 335087).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 335087 ++ w
  = (1, 1) :: repeat (1, 2) 335089 ++ w.
Proof. intro w. rewrite NUM78ssfk. reflexivity. Qed.
Lemma NUM78tfk1 : 72585 = S (S (S 72582)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfk2 : 45878 = S 45877.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfk3 : 72583 = S 72582.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssflX : 10298636490 = 1048576 * 9821 + 571594.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssflX : 571594 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssflX : 10298636490 / 1048576 = 9821.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssflX E78ssflX). Qed.
Lemma M78ssflX : 10298636490 mod 1048576 = 571594.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssflX E78ssflX). Qed.
Lemma E78ssflY : 10298636488 = 1048576 * 9821 + 571592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssflY : 571592 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssflY : 10298636488 / 1048576 = 9821.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssflY E78ssflY). Qed.
Lemma M78ssflY : 10298636488 mod 1048576 = 571592.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssflY E78ssflY). Qed.
Lemma E78ssfl : 571592 + 2 = 571594.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssfl : 10298636490 = S (S 10298636488).
Proof.
  rewrite <- (ADD2S 10298636488).
  rewrite (Nat.div_mod_eq 10298636490 1048576) at 1.
  rewrite D78ssflX, M78ssflX.
  rewrite (Nat.div_mod_eq 10298636488 1048576).
  rewrite D78ssflY, M78ssflY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssfl).
  reflexivity.
Qed.
Lemma REP78fl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10298636488 ++ w
  = (1, 1) :: repeat (1, 2) 10298636490 ++ w.
Proof. intro w. rewrite NUM78ssfl. reflexivity. Qed.
Lemma NUM78tfl1 : 6426684942 = S (S (S 6426684939)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfl2 : 928263184 = S 928263183.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfl3 : 6426684940 = S 6426684939.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssfmX : 928263184 = 1048576 * 885 + 273424.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfmX : 273424 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfmX : 928263184 / 1048576 = 885.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfmX E78ssfmX). Qed.
Lemma M78ssfmX : 928263184 mod 1048576 = 273424.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfmX E78ssfmX). Qed.
Lemma E78ssfmY : 928263182 = 1048576 * 885 + 273422.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfmY : 273422 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfmY : 928263182 / 1048576 = 885.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfmY E78ssfmY). Qed.
Lemma M78ssfmY : 928263182 mod 1048576 = 273422.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfmY E78ssfmY). Qed.
Lemma E78ssfm : 273422 + 2 = 273424.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssfm : 928263184 = S (S 928263182).
Proof.
  rewrite <- (ADD2S 928263182).
  rewrite (Nat.div_mod_eq 928263184 1048576) at 1.
  rewrite D78ssfmX, M78ssfmX.
  rewrite (Nat.div_mod_eq 928263182 1048576).
  rewrite D78ssfmY, M78ssfmY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssfm).
  reflexivity.
Qed.
Lemma REP78fm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 928263182 ++ w
  = (1, 1) :: repeat (1, 2) 928263184 ++ w.
Proof. intro w. rewrite NUM78ssfm. reflexivity. Qed.
Lemma NUM78tfm1 : 113990300 = S (S (S 113990297)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfm2 : 4152778 = S 4152777.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfm3 : 113990298 = S 113990297.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfn : 4152778 = S (S 4152776).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4152776 ++ w
  = (1, 1) :: repeat (1, 2) 4152778 ++ w.
Proof. intro w. rewrite NUM78ssfn. reflexivity. Qed.
Lemma NUM78tfn1 : 742765 = S (S (S 742762)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfn2 : 380967 = S 380966.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfn3 : 742763 = S 742762.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfo : 9048324 = S (S 9048322).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fo : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9048322 ++ w
  = (1, 1) :: repeat (1, 2) 9048324 ++ w.
Proof. intro w. rewrite NUM78ssfo. reflexivity. Qed.
Lemma NUM78tfo1 : 4533745 = S (S (S 4533742)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfo2 : 6143 = S 6142.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfo3 : 4533743 = S 4533742.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfp : 292666 = S (S 292664).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 292664 ++ w
  = (1, 1) :: repeat (1, 2) 292666 ++ w.
Proof. intro w. rewrite NUM78ssfp. reflexivity. Qed.
Lemma NUM78tfp1 : 166712 = S (S (S 166709)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfp2 : 16676 = S 16675.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfp3 : 166710 = S 166709.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfq : 585336 = S (S 585334).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 585334 ++ w
  = (1, 1) :: repeat (1, 2) 585336 ++ w.
Proof. intro w. rewrite NUM78ssfq. reflexivity. Qed.
Lemma NUM78tfq1 : 359173 = S (S (S 359170)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfq2 : 66851 = S 66850.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfq3 : 359171 = S 359170.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfr : 20407276 = S (S 20407274).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20407274 ++ w
  = (1, 1) :: repeat (1, 2) 20407276 ++ w.
Proof. intro w. rewrite NUM78ssfr. reflexivity. Qed.
Lemma NUM78tfr1 : 10444468 = S (S (S 10444465)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfr2 : 745522 = S 745521.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfr3 : 10444466 = S 10444465.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfs : 745522 = S (S 745520).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 745520 ++ w
  = (1, 1) :: repeat (1, 2) 745522 ++ w.
Proof. intro w. rewrite NUM78ssfs. reflexivity. Qed.
Lemma NUM78tfs1 : 80965 = S (S (S 80962)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfs2 : 7468 = S 7467.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfs3 : 80963 = S 80962.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssft : 1522604 = S (S 1522602).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ft : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1522602 ++ w
  = (1, 1) :: repeat (1, 2) 1522604 ++ w.
Proof. intro w. rewrite NUM78ssft. reflexivity. Qed.
Lemma NUM78tft1 : 783280 = S (S (S 783277)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tft2 : 20526 = S 20525.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tft3 : 783278 = S 783277.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfu : 182826 = S (S 182824).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 182824 ++ w
  = (1, 1) :: repeat (1, 2) 182826 ++ w.
Proof. intro w. rewrite NUM78ssfu. reflexivity. Qed.
Lemma NUM78tfu1 : 108672 = S (S (S 108669)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfu2 : 13497 = S 13496.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfu3 : 108670 = S 108669.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssfvX : 1856526372 = 1048576 * 1770 + 546852.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfvX : 546852 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfvX : 1856526372 / 1048576 = 1770.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfvX E78ssfvX). Qed.
Lemma M78ssfvX : 1856526372 mod 1048576 = 546852.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfvX E78ssfvX). Qed.
Lemma E78ssfvY : 1856526370 = 1048576 * 1770 + 546850.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfvY : 546850 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfvY : 1856526370 / 1048576 = 1770.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfvY E78ssfvY). Qed.
Lemma M78ssfvY : 1856526370 mod 1048576 = 546850.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfvY E78ssfvY). Qed.
Lemma E78ssfv : 546850 + 2 = 546852.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssfv : 1856526372 = S (S 1856526370).
Proof.
  rewrite <- (ADD2S 1856526370).
  rewrite (Nat.div_mod_eq 1856526372 1048576) at 1.
  rewrite D78ssfvX, M78ssfvX.
  rewrite (Nat.div_mod_eq 1856526370 1048576).
  rewrite D78ssfvY, M78ssfvY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssfv).
  reflexivity.
Qed.
Lemma REP78fv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1856526370 ++ w
  = (1, 1) :: repeat (1, 2) 1856526372 ++ w.
Proof. intro w. rewrite NUM78ssfv. reflexivity. Qed.
Lemma NUM78tfv1 : 975036721 = S (S (S 975036718)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfv2 : 40814555 = S 40814554.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfv3 : 975036719 = S 975036718.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssfwX : 40814555 = 1048576 * 38 + 968667.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfwX : 968667 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfwX : 40814555 / 1048576 = 38.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfwX E78ssfwX). Qed.
Lemma M78ssfwX : 40814555 mod 1048576 = 968667.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfwX E78ssfwX). Qed.
Lemma E78ssfwY : 40814553 = 1048576 * 38 + 968665.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssfwY : 968665 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssfwY : 40814553 / 1048576 = 38.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssfwY E78ssfwY). Qed.
Lemma M78ssfwY : 40814553 mod 1048576 = 968665.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssfwY E78ssfwY). Qed.
Lemma E78ssfw : 968665 + 2 = 968667.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssfw : 40814555 = S (S 40814553).
Proof.
  rewrite <- (ADD2S 40814553).
  rewrite (Nat.div_mod_eq 40814555 1048576) at 1.
  rewrite D78ssfwX, M78ssfwX.
  rewrite (Nat.div_mod_eq 40814553 1048576).
  rewrite D78ssfwY, M78ssfwY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssfw).
  reflexivity.
Qed.
Lemma REP78fw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 40814553 ++ w
  = (1, 1) :: repeat (1, 2) 40814555 ++ w.
Proof. intro w. rewrite NUM78ssfw. reflexivity. Qed.
Lemma NUM78tfw1 : 26315487 = S (S (S 26315484)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfw2 : 3045211 = S 3045210.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfw3 : 26315485 = S 26315484.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfx : 3045211 = S (S 3045209).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3045209 ++ w
  = (1, 1) :: repeat (1, 2) 3045211 ++ w.
Proof. intro w. rewrite NUM78ssfx. reflexivity. Qed.
Lemma NUM78tfx1 : 1648639 = S (S (S 1648636)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfx2 : 365655 = S 365654.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfx3 : 1648637 = S 1648636.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfy : 365655 = S (S 365653).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fy : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 365653 ++ w
  = (1, 1) :: repeat (1, 2) 365655 ++ w.
Proof. intro w. rewrite NUM78ssfy. reflexivity. Qed.
Lemma NUM78tfy1 : 199499 = S (S (S 199496)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfy2 : 74149 = S 74148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfy3 : 199497 = S 199496.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssfz : 7007752 = S (S 7007750).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78fz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7007750 ++ w
  = (1, 1) :: repeat (1, 2) 7007752 ++ w.
Proof. intro w. rewrite NUM78ssfz. reflexivity. Qed.
Lemma NUM78tfz1 : 3827723 = S (S (S 3827720)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfz2 : 513957 = S 513956.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tfz3 : 3827721 = S 3827720.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssga : 513957 = S (S 513955).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ga : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 513955 ++ w
  = (1, 1) :: repeat (1, 2) 513957 ++ w.
Proof. intro w. rewrite NUM78ssga. reflexivity. Qed.
Lemma NUM78tga1 : 94898 = S (S (S 94895)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tga2 : 13211 = S 13210.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tga3 : 94896 = S 94895.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgb : 1027918 = S (S 1027916).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1027916 ++ w
  = (1, 1) :: repeat (1, 2) 1027918 ++ w.
Proof. intro w. rewrite NUM78ssgb. reflexivity. Qed.
Lemma NUM78tgb1 : 529576 = S (S (S 529573)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgb2 : 52855 = S 52854.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgb3 : 529574 = S 529573.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgcX : 87838670 = 1048576 * 83 + 806862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgcX : 806862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgcX : 87838670 / 1048576 = 83.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgcX E78ssgcX). Qed.
Lemma M78ssgcX : 87838670 mod 1048576 = 806862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgcX E78ssgcX). Qed.
Lemma E78ssgcY : 87838668 = 1048576 * 83 + 806860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgcY : 806860 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgcY : 87838668 / 1048576 = 83.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgcY E78ssgcY). Qed.
Lemma M78ssgcY : 87838668 mod 1048576 = 806860.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgcY E78ssgcY). Qed.
Lemma E78ssgc : 806860 + 2 = 806862.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgc : 87838670 = S (S 87838668).
Proof.
  rewrite <- (ADD2S 87838668).
  rewrite (Nat.div_mod_eq 87838670 1048576) at 1.
  rewrite D78ssgcX, M78ssgcX.
  rewrite (Nat.div_mod_eq 87838668 1048576).
  rewrite D78ssgcY, M78ssgcY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgc).
  reflexivity.
Qed.
Lemma REP78gc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 87838668 ++ w
  = (1, 1) :: repeat (1, 2) 87838670 ++ w.
Proof. intro w. rewrite NUM78ssgc. reflexivity. Qed.
Lemma NUM78tgc1 : 55574031 = S (S (S 55574028)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgc2 : 9063592 = S 9063591.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgc3 : 55574029 = S 55574028.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgd : 9063592 = S (S 9063590).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9063590 ++ w
  = (1, 1) :: repeat (1, 2) 9063592 ++ w.
Proof. intro w. rewrite NUM78ssgd. reflexivity. Qed.
Lemma NUM78tgd1 : 1220655 = S (S (S 1220652)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgd2 : 275665 = S 275664.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgd3 : 1220653 = S 1220652.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssge : 275665 = S (S 275663).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ge : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 275663 ++ w
  = (1, 1) :: repeat (1, 2) 275665 ++ w.
Proof. intro w. rewrite NUM78ssge. reflexivity. Qed.
Lemma NUM78tge1 : 145704 = S (S (S 145701)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tge2 : 15211 = S 15210.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tge3 : 145702 = S 145701.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgfX : 213124188 = 1048576 * 203 + 263260.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgfX : 263260 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgfX : 213124188 / 1048576 = 203.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgfX E78ssgfX). Qed.
Lemma M78ssgfX : 213124188 mod 1048576 = 263260.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgfX E78ssgfX). Qed.
Lemma E78ssgfY : 213124186 = 1048576 * 203 + 263258.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgfY : 263258 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgfY : 213124186 / 1048576 = 203.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgfY E78ssgfY). Qed.
Lemma M78ssgfY : 213124186 mod 1048576 = 263258.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgfY E78ssgfY). Qed.
Lemma E78ssgf : 263258 + 2 = 263260.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgf : 213124188 = S (S 213124186).
Proof.
  rewrite <- (ADD2S 213124186).
  rewrite (Nat.div_mod_eq 213124188 1048576) at 1.
  rewrite D78ssgfX, M78ssgfX.
  rewrite (Nat.div_mod_eq 213124186 1048576).
  rewrite D78ssgfY, M78ssgfY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgf).
  reflexivity.
Qed.
Lemma REP78gf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 213124186 ++ w
  = (1, 1) :: repeat (1, 2) 213124188 ++ w.
Proof. intro w. rewrite NUM78ssgf. reflexivity. Qed.
Lemma NUM78tgf1 : 106635180 = S (S (S 106635177)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgf2 : 9614926 = S 9614925.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgf3 : 106635178 = S 106635177.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgg : 9614926 = S (S 9614924).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9614924 ++ w
  = (1, 1) :: repeat (1, 2) 9614926 ++ w.
Proof. intro w. rewrite NUM78ssgg. reflexivity. Qed.
Lemma NUM78tgg1 : 329926 = S (S (S 329923)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgg2 : 62621 = S 62620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgg3 : 329924 = S 329923.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgh : 19229856 = S (S 19229854).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 19229854 ++ w
  = (1, 1) :: repeat (1, 2) 19229856 ++ w.
Proof. intro w. rewrite NUM78ssgh. reflexivity. Qed.
Lemma NUM78tgh1 : 9819607 = S (S (S 9819604)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgh2 : 125245 = S 125244.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgh3 : 9819605 = S 9819604.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgi : 250494 = S (S 250492).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 250492 ++ w
  = (1, 1) :: repeat (1, 2) 250494 ++ w.
Proof. intro w. rewrite NUM78ssgi. reflexivity. Qed.
Lemma NUM78tgi1 : 162082 = S (S (S 162079)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgi2 : 38831 = S 38830.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgi3 : 162080 = S 162079.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgj : 500992 = S (S 500990).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 500990 ++ w
  = (1, 1) :: repeat (1, 2) 500992 ++ w.
Proof. intro w. rewrite NUM78ssgj. reflexivity. Qed.
Lemma NUM78tgj1 : 334911 = S (S (S 334908)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgj2 : 94061 = S 94060.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgj3 : 334909 = S 334908.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgk : 1148774 = S (S 1148772).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1148772 ++ w
  = (1, 1) :: repeat (1, 2) 1148774 ++ w.
Proof. intro w. rewrite NUM78ssgk. reflexivity. Qed.
Lemma NUM78tgk1 : 707824 = S (S (S 707821)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgk2 : 115161 = S 115160.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgk3 : 707822 = S 707821.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgl : 230326 = S (S 230324).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 230324 ++ w
  = (1, 1) :: repeat (1, 2) 230326 ++ w.
Proof. intro w. rewrite NUM78ssgl. reflexivity. Qed.
Lemma NUM78tgl1 : 118734 = S (S (S 118731)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgl2 : 6677 = S 6676.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgl3 : 118732 = S 118731.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgm : 2297552 = S (S 2297550).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2297550 ++ w
  = (1, 1) :: repeat (1, 2) 2297552 ++ w.
Proof. intro w. rewrite NUM78ssgm. reflexivity. Qed.
Lemma NUM78tgm1 : 1165619 = S (S (S 1165616)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgm2 : 460655 = S 460654.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgm3 : 1165617 = S 1165616.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgn : 460655 = S (S 460653).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 460653 ++ w
  = (1, 1) :: repeat (1, 2) 460655 ++ w.
Proof. intro w. rewrite NUM78ssgn. reflexivity. Qed.
Lemma NUM78tgn1 : 255543 = S (S (S 255540)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgn2 : 59513 = S 59512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgn3 : 255541 = S 255540.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgoX : 7838800057222 = 1048576 * 7475662 + 299910.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgoX : 299910 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgoX : 7838800057222 / 1048576 = 7475662.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgoX E78ssgoX). Qed.
Lemma M78ssgoX : 7838800057222 mod 1048576 = 299910.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgoX E78ssgoX). Qed.
Lemma E78ssgoY : 7838800057220 = 1048576 * 7475662 + 299908.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgoY : 299908 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgoY : 7838800057220 / 1048576 = 7475662.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgoY E78ssgoY). Qed.
Lemma M78ssgoY : 7838800057220 mod 1048576 = 299908.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgoY E78ssgoY). Qed.
Lemma E78ssgo : 299908 + 2 = 299910.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgo : 7838800057222 = S (S 7838800057220).
Proof.
  rewrite <- (ADD2S 7838800057220).
  rewrite (Nat.div_mod_eq 7838800057222 1048576) at 1.
  rewrite D78ssgoX, M78ssgoX.
  rewrite (Nat.div_mod_eq 7838800057220 1048576).
  rewrite D78ssgoY, M78ssgoY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgo).
  reflexivity.
Qed.
Lemma REP78go : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7838800057220 ++ w
  = (1, 1) :: repeat (1, 2) 7838800057222 ++ w.
Proof. intro w. rewrite NUM78ssgo. reflexivity. Qed.
Lemma NUM78tgo1 : 4337230176820 = S (S (S 4337230176817)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgo2 : 1034906998331 = S 1034906998330.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgo3 : 4337230176818 = S 4337230176817.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgpX : 1034906998331 = 1048576 * 986964 + 235067.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgpX : 235067 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgpX : 1034906998331 / 1048576 = 986964.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgpX E78ssgpX). Qed.
Lemma M78ssgpX : 1034906998331 mod 1048576 = 235067.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgpX E78ssgpX). Qed.
Lemma E78ssgpY : 1034906998329 = 1048576 * 986964 + 235065.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgpY : 235065 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgpY : 1034906998329 / 1048576 = 986964.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgpY E78ssgpY). Qed.
Lemma M78ssgpY : 1034906998329 mod 1048576 = 235065.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgpY E78ssgpY). Qed.
Lemma E78ssgp : 235065 + 2 = 235067.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgp : 1034906998331 = S (S 1034906998329).
Proof.
  rewrite <- (ADD2S 1034906998329).
  rewrite (Nat.div_mod_eq 1034906998331 1048576) at 1.
  rewrite D78ssgpX, M78ssgpX.
  rewrite (Nat.div_mod_eq 1034906998329 1048576).
  rewrite D78ssgpY, M78ssgpY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgp).
  reflexivity.
Qed.
Lemma REP78gp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1034906998329 ++ w
  = (1, 1) :: repeat (1, 2) 1034906998331 ++ w.
Proof. intro w. rewrite NUM78ssgp. reflexivity. Qed.
Lemma NUM78tgp1 : 565830565647 = S (S (S 565830565644)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgp2 : 200934202143 = S 200934202142.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgp3 : 565830565645 = S 565830565644.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgqX : 200934202143 = 1048576 * 191625 + 826143.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgqX : 826143 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgqX : 200934202143 / 1048576 = 191625.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgqX E78ssgqX). Qed.
Lemma M78ssgqX : 200934202143 mod 1048576 = 826143.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgqX E78ssgqX). Qed.
Lemma E78ssgqY : 200934202141 = 1048576 * 191625 + 826141.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgqY : 826141 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgqY : 200934202141 / 1048576 = 191625.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgqY E78ssgqY). Qed.
Lemma M78ssgqY : 200934202141 mod 1048576 = 826141.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgqY E78ssgqY). Qed.
Lemma E78ssgq : 826141 + 2 = 826143.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgq : 200934202143 = S (S 200934202141).
Proof.
  rewrite <- (ADD2S 200934202141).
  rewrite (Nat.div_mod_eq 200934202143 1048576) at 1.
  rewrite D78ssgqX, M78ssgqX.
  rewrite (Nat.div_mod_eq 200934202141 1048576).
  rewrite D78ssgqY, M78ssgqY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgq).
  reflexivity.
Qed.
Lemma REP78gq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 200934202141 ++ w
  = (1, 1) :: repeat (1, 2) 200934202143 ++ w.
Proof. intro w. rewrite NUM78ssgq. reflexivity. Qed.
Lemma NUM78tgq1 : 115229426014 = S (S (S 115229426011)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgq2 : 11155742315 = S 11155742314.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgq3 : 115229426012 = S 115229426011.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgrX : 11155742315 = 1048576 * 10638 + 990827.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgrX : 990827 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgrX : 11155742315 / 1048576 = 10638.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgrX E78ssgrX). Qed.
Lemma M78ssgrX : 11155742315 mod 1048576 = 990827.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgrX E78ssgrX). Qed.
Lemma E78ssgrY : 11155742313 = 1048576 * 10638 + 990825.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgrY : 990825 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgrY : 11155742313 / 1048576 = 10638.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgrY E78ssgrY). Qed.
Lemma M78ssgrY : 11155742313 mod 1048576 = 990825.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgrY E78ssgrY). Qed.
Lemma E78ssgr : 990825 + 2 = 990827.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgr : 11155742315 = S (S 11155742313).
Proof.
  rewrite <- (ADD2S 11155742313).
  rewrite (Nat.div_mod_eq 11155742315 1048576) at 1.
  rewrite D78ssgrX, M78ssgrX.
  rewrite (Nat.div_mod_eq 11155742313 1048576).
  rewrite D78ssgrY, M78ssgrY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgr).
  reflexivity.
Qed.
Lemma REP78gr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11155742313 ++ w
  = (1, 1) :: repeat (1, 2) 11155742315 ++ w.
Proof. intro w. rewrite NUM78ssgr. reflexivity. Qed.
Lemma NUM78tgr1 : 4004534635 = S (S (S 4004534632)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgr2 : 2282774752 = S 2282774751.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgr3 : 4004534633 = S 4004534632.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgsX : 26316019268 = 1048576 * 25096 + 955972.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgsX : 955972 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgsX : 26316019268 / 1048576 = 25096.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgsX E78ssgsX). Qed.
Lemma M78ssgsX : 26316019268 mod 1048576 = 955972.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgsX E78ssgsX). Qed.
Lemma E78ssgsY : 26316019266 = 1048576 * 25096 + 955970.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgsY : 955970 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgsY : 26316019266 / 1048576 = 25096.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgsY E78ssgsY). Qed.
Lemma M78ssgsY : 26316019266 mod 1048576 = 955970.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgsY E78ssgsY). Qed.
Lemma E78ssgs : 955970 + 2 = 955972.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgs : 26316019268 = S (S 26316019266).
Proof.
  rewrite <- (ADD2S 26316019266).
  rewrite (Nat.div_mod_eq 26316019268 1048576) at 1.
  rewrite D78ssgsX, M78ssgsX.
  rewrite (Nat.div_mod_eq 26316019266 1048576).
  rewrite D78ssgsY, M78ssgsY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgs).
  reflexivity.
Qed.
Lemma REP78gs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 26316019266 ++ w
  = (1, 1) :: repeat (1, 2) 26316019268 ++ w.
Proof. intro w. rewrite NUM78ssgs. reflexivity. Qed.
Lemma NUM78tgs1 : 13438517067 = S (S (S 13438517064)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgs2 : 262069799 = S 262069798.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgs3 : 13438517065 = S 13438517064.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssgtX : 262069799 = 1048576 * 249 + 974375.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgtX : 974375 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgtX : 262069799 / 1048576 = 249.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgtX E78ssgtX). Qed.
Lemma M78ssgtX : 262069799 mod 1048576 = 974375.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgtX E78ssgtX). Qed.
Lemma E78ssgtY : 262069797 = 1048576 * 249 + 974373.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssgtY : 974373 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssgtY : 262069797 / 1048576 = 249.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssgtY E78ssgtY). Qed.
Lemma M78ssgtY : 262069797 mod 1048576 = 974373.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssgtY E78ssgtY). Qed.
Lemma E78ssgt : 974373 + 2 = 974375.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgt : 262069799 = S (S 262069797).
Proof.
  rewrite <- (ADD2S 262069797).
  rewrite (Nat.div_mod_eq 262069799 1048576) at 1.
  rewrite D78ssgtX, M78ssgtX.
  rewrite (Nat.div_mod_eq 262069797 1048576).
  rewrite D78ssgtY, M78ssgtY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgt).
  reflexivity.
Qed.
Lemma REP78gt : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 262069797 ++ w
  = (1, 1) :: repeat (1, 2) 262069799 ++ w.
Proof. intro w. rewrite NUM78ssgt. reflexivity. Qed.
Lemma NUM78tgt1 : 39633197 = S (S (S 39633194)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgt2 : 24069270 = S 24069269.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgt3 : 39633195 = S 39633194.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssguX : 563772798 = 1048576 * 537 + 687486.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssguX : 687486 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssguX : 563772798 / 1048576 = 537.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssguX E78ssguX). Qed.
Lemma M78ssguX : 563772798 mod 1048576 = 687486.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssguX E78ssguX). Qed.
Lemma E78ssguY : 563772796 = 1048576 * 537 + 687484.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssguY : 687484 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssguY : 563772796 / 1048576 = 537.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssguY E78ssguY). Qed.
Lemma M78ssguY : 563772796 mod 1048576 = 687484.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssguY E78ssguY). Qed.
Lemma E78ssgu : 687484 + 2 = 687486.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssgu : 563772798 = S (S 563772796).
Proof.
  rewrite <- (ADD2S 563772796).
  rewrite (Nat.div_mod_eq 563772798 1048576) at 1.
  rewrite D78ssguX, M78ssguX.
  rewrite (Nat.div_mod_eq 563772796 1048576).
  rewrite D78ssguY, M78ssguY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssgu).
  reflexivity.
Qed.
Lemma REP78gu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 563772796 ++ w
  = (1, 1) :: repeat (1, 2) 563772798 ++ w.
Proof. intro w. rewrite NUM78ssgu. reflexivity. Qed.
Lemma NUM78tgu1 : 286139069 = S (S (S 286139066)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgu2 : 3355380 = S 3355379.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgu3 : 286139067 = S 286139066.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgv : 3355380 = S (S 3355378).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3355378 ++ w
  = (1, 1) :: repeat (1, 2) 3355380 ++ w.
Proof. intro w. rewrite NUM78ssgv. reflexivity. Qed.
Lemma NUM78tgv1 : 579685 = S (S (S 579682)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgv2 : 83000 = S 82999.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgv3 : 579683 = S 579682.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgw : 179614 = S (S 179612).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 179612 ++ w
  = (1, 1) :: repeat (1, 2) 179614 ++ w.
Proof. intro w. rewrite NUM78ssgw. reflexivity. Qed.
Lemma NUM78tgw1 : 90013 = S (S (S 90010)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgw2 : 264 = S 263.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgw3 : 90011 = S 90010.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgx : 6765216 = S (S 6765214).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6765214 ++ w
  = (1, 1) :: repeat (1, 2) 6765216 ++ w.
Proof. intro w. rewrite NUM78ssgx. reflexivity. Qed.
Lemma NUM78tgx1 : 3721006 = S (S (S 3721003)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgx2 : 232256 = S 232255.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgx3 : 3721004 = S 3721003.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgy : 232256 = S (S 232254).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gy : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 232254 ++ w
  = (1, 1) :: repeat (1, 2) 232256 ++ w.
Proof. intro w. rewrite NUM78ssgy. reflexivity. Qed.
Lemma NUM78tgy1 : 27914 = S (S (S 27911)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgy2 : 3197 = S 3196.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgy3 : 27912 = S 27911.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssgz : 464516 = S (S 464514).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78gz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 464514 ++ w
  = (1, 1) :: repeat (1, 2) 464516 ++ w.
Proof. intro w. rewrite NUM78ssgz. reflexivity. Qed.
Lemma NUM78tgz1 : 240975 = S (S (S 240972)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgz2 : 12799 = S 12798.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tgz3 : 240973 = S 240972.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssha : 969086 = S (S 969084).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ha : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 969084 ++ w
  = (1, 1) :: repeat (1, 2) 969086 ++ w.
Proof. intro w. rewrite NUM78ssha. reflexivity. Qed.
Lemma NUM78tha1 : 582220 = S (S (S 582217)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tha2 : 63063 = S 63062.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tha3 : 582218 = S 582217.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshb : 13530436 = S (S 13530434).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13530434 ++ w
  = (1, 1) :: repeat (1, 2) 13530436 ++ w.
Proof. intro w. rewrite NUM78sshb. reflexivity. Qed.
Lemma NUM78thb1 : 7154499 = S (S (S 7154496)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thb2 : 1938175 = S 1938174.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thb3 : 7154497 = S 7154496.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshc : 1938175 = S (S 1938173).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1938173 ++ w
  = (1, 1) :: repeat (1, 2) 1938175 ++ w.
Proof. intro w. rewrite NUM78sshc. reflexivity. Qed.
Lemma NUM78thc1 : 1124487 = S (S (S 1124484)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thc2 : 300691 = S 300690.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thc3 : 1124485 = S 1124484.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshd : 300691 = S (S 300689).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 300689 ++ w
  = (1, 1) :: repeat (1, 2) 300691 ++ w.
Proof. intro w. rewrite NUM78sshd. reflexivity. Qed.
Lemma NUM78thd1 : 168399 = S (S (S 168396)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thd2 : 32447 = S 32446.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thd3 : 168397 = S 168396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshe : 30339022 = S (S 30339020).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78he : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 30339020 ++ w
  = (1, 1) :: repeat (1, 2) 30339022 ++ w.
Proof. intro w. rewrite NUM78sshe. reflexivity. Qed.
Lemma NUM78the1 : 17929892 = S (S (S 17929889)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78the2 : 2643063 = S 2643062.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78the3 : 17929890 = S 17929889.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshf : 2643063 = S (S 2643061).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2643061 ++ w
  = (1, 1) :: repeat (1, 2) 2643063 ++ w.
Proof. intro w. rewrite NUM78sshf. reflexivity. Qed.
Lemma NUM78thf1 : 378085 = S (S (S 378082)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thf2 : 43723 = S 43722.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thf3 : 378083 = S 378082.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshg : 5397912 = S (S 5397910).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5397910 ++ w
  = (1, 1) :: repeat (1, 2) 5397912 ++ w.
Proof. intro w. rewrite NUM78sshg. reflexivity. Qed.
Lemma NUM78thg1 : 2839207 = S (S (S 2839204)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thg2 : 107002 = S 107001.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thg3 : 2839205 = S 2839204.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshh : 218010 = S (S 218008).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 218008 ++ w
  = (1, 1) :: repeat (1, 2) 218010 ++ w.
Proof. intro w. rewrite NUM78sshh. reflexivity. Qed.
Lemma NUM78thh1 : 112680 = S (S (S 112677)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thh2 : 3122 = S 3121.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thh3 : 112678 = S 112677.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshi : 436024 = S (S 436022).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 436022 ++ w
  = (1, 1) :: repeat (1, 2) 436024 ++ w.
Proof. intro w. rewrite NUM78sshi. reflexivity. Qed.
Lemma NUM78thi1 : 280355 = S (S (S 280352)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thi2 : 31467 = S 31466.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thi3 : 280353 = S 280352.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sshjX : 60678048 = 1048576 * 57 + 909216.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshjX : 909216 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshjX : 60678048 / 1048576 = 57.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshjX E78sshjX). Qed.
Lemma M78sshjX : 60678048 mod 1048576 = 909216.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshjX E78sshjX). Qed.
Lemma E78sshjY : 60678046 = 1048576 * 57 + 909214.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshjY : 909214 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshjY : 60678046 / 1048576 = 57.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshjY E78sshjY). Qed.
Lemma M78sshjY : 60678046 mod 1048576 = 909214.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshjY E78sshjY). Qed.
Lemma E78sshj : 909214 + 2 = 909216.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sshj : 60678048 = S (S 60678046).
Proof.
  rewrite <- (ADD2S 60678046).
  rewrite (Nat.div_mod_eq 60678048 1048576) at 1.
  rewrite D78sshjX, M78sshjX.
  rewrite (Nat.div_mod_eq 60678046 1048576).
  rewrite D78sshjY, M78sshjY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sshj).
  reflexivity.
Qed.
Lemma REP78hj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 60678046 ++ w
  = (1, 1) :: repeat (1, 2) 60678048 ++ w.
Proof. intro w. rewrite NUM78sshj. reflexivity. Qed.
Lemma NUM78thj1 : 32186959 = S (S (S 32186956)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thj2 : 12112955 = S 12112954.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thj3 : 32186957 = S 32186956.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshk : 12112955 = S (S 12112953).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 12112953 ++ w
  = (1, 1) :: repeat (1, 2) 12112955 ++ w.
Proof. intro w. rewrite NUM78sshk. reflexivity. Qed.
Lemma NUM78thk1 : 6361504 = S (S (S 6361501)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thk2 : 561904 = S 561903.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thk3 : 6361502 = S 6361501.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshl : 561904 = S (S 561902).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 561902 ++ w
  = (1, 1) :: repeat (1, 2) 561904 ++ w.
Proof. intro w. rewrite NUM78sshl. reflexivity. Qed.
Lemma NUM78thl1 : 70533 = S (S (S 70530)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thl2 : 26501 = S 26500.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thl3 : 70531 = S 70530.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshm : 1141340 = S (S 1141338).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1141338 ++ w
  = (1, 1) :: repeat (1, 2) 1141340 ++ w.
Proof. intro w. rewrite NUM78sshm. reflexivity. Qed.
Lemma NUM78thm1 : 614910 = S (S (S 614907)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thm2 : 37922 = S 37921.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thm3 : 614908 = S 614907.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sshnX : 1184348454 = 1048576 * 1129 + 506150.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshnX : 506150 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshnX : 1184348454 / 1048576 = 1129.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshnX E78sshnX). Qed.
Lemma M78sshnX : 1184348454 mod 1048576 = 506150.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshnX E78sshnX). Qed.
Lemma E78sshnY : 1184348452 = 1048576 * 1129 + 506148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshnY : 506148 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshnY : 1184348452 / 1048576 = 1129.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshnY E78sshnY). Qed.
Lemma M78sshnY : 1184348452 mod 1048576 = 506148.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshnY E78sshnY). Qed.
Lemma E78sshn : 506148 + 2 = 506150.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sshn : 1184348454 = S (S 1184348452).
Proof.
  rewrite <- (ADD2S 1184348452).
  rewrite (Nat.div_mod_eq 1184348454 1048576) at 1.
  rewrite D78sshnX, M78sshnX.
  rewrite (Nat.div_mod_eq 1184348452 1048576).
  rewrite D78sshnY, M78sshnY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sshn).
  reflexivity.
Qed.
Lemma REP78hn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1184348452 ++ w
  = (1, 1) :: repeat (1, 2) 1184348454 ++ w.
Proof. intro w. rewrite NUM78sshn. reflexivity. Qed.
Lemma NUM78thn1 : 693089944 = S (S (S 693089941)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thn2 : 84903962 = S 84903961.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thn3 : 693089942 = S 693089941.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sshoX : 84903962 = 1048576 * 80 + 1017882.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshoX : 1017882 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshoX : 84903962 / 1048576 = 80.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshoX E78sshoX). Qed.
Lemma M78sshoX : 84903962 mod 1048576 = 1017882.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshoX E78sshoX). Qed.
Lemma E78sshoY : 84903960 = 1048576 * 80 + 1017880.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshoY : 1017880 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshoY : 84903960 / 1048576 = 80.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshoY E78sshoY). Qed.
Lemma M78sshoY : 84903960 mod 1048576 = 1017880.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshoY E78sshoY). Qed.
Lemma E78ssho : 1017880 + 2 = 1017882.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssho : 84903962 = S (S 84903960).
Proof.
  rewrite <- (ADD2S 84903960).
  rewrite (Nat.div_mod_eq 84903962 1048576) at 1.
  rewrite D78sshoX, M78sshoX.
  rewrite (Nat.div_mod_eq 84903960 1048576).
  rewrite D78sshoY, M78sshoY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssho).
  reflexivity.
Qed.
Lemma REP78ho : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 84903960 ++ w
  = (1, 1) :: repeat (1, 2) 84903962 ++ w.
Proof. intro w. rewrite NUM78ssho. reflexivity. Qed.
Lemma NUM78tho1 : 15067966 = S (S (S 15067963)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tho2 : 2282683 = S 2282682.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tho3 : 15067964 = S 15067963.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshp : 2282683 = S (S 2282681).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2282681 ++ w
  = (1, 1) :: repeat (1, 2) 2282683 ++ w.
Proof. intro w. rewrite NUM78sshp. reflexivity. Qed.
Lemma NUM78thp1 : 1182775 = S (S (S 1182772)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thp2 : 334043 = S 334042.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thp3 : 1182773 = S 1182772.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshq : 334043 = S (S 334041).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 334041 ++ w
  = (1, 1) :: repeat (1, 2) 334043 ++ w.
Proof. intro w. rewrite NUM78sshq. reflexivity. Qed.
Lemma NUM78thq1 : 189369 = S (S (S 189366)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thq2 : 55531 = S 55530.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thq3 : 189367 = S 189366.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshr : 5080056 = S (S 5080054).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5080054 ++ w
  = (1, 1) :: repeat (1, 2) 5080056 ++ w.
Proof. intro w. rewrite NUM78sshr. reflexivity. Qed.
Lemma NUM78thr1 : 3029077 = S (S (S 3029074)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thr2 : 450237 = S 450236.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thr3 : 3029075 = S 3029074.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshs : 450237 = S (S 450235).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 450235 ++ w
  = (1, 1) :: repeat (1, 2) 450237 ++ w.
Proof. intro w. rewrite NUM78sshs. reflexivity. Qed.
Lemma NUM78ths1 : 75123 = S (S (S 75120)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ths2 : 12643 = S 12642.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ths3 : 75121 = S 75120.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssht : 950312 = S (S 950310).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ht : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 950310 ++ w
  = (1, 1) :: repeat (1, 2) 950312 ++ w.
Proof. intro w. rewrite NUM78ssht. reflexivity. Qed.
Lemma NUM78tht1 : 478625 = S (S (S 478622)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tht2 : 14264 = S 14263.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tht3 : 478623 = S 478622.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78sshuX : 169807928 = 1048576 * 161 + 987192.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshuX : 987192 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshuX : 169807928 / 1048576 = 161.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshuX E78sshuX). Qed.
Lemma M78sshuX : 169807928 mod 1048576 = 987192.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshuX E78sshuX). Qed.
Lemma E78sshuY : 169807926 = 1048576 * 161 + 987190.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78sshuY : 987190 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78sshuY : 169807926 / 1048576 = 161.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78sshuY E78sshuY). Qed.
Lemma M78sshuY : 169807926 mod 1048576 = 987190.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78sshuY E78sshuY). Qed.
Lemma E78sshu : 987190 + 2 = 987192.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78sshu : 169807928 = S (S 169807926).
Proof.
  rewrite <- (ADD2S 169807926).
  rewrite (Nat.div_mod_eq 169807928 1048576) at 1.
  rewrite D78sshuX, M78sshuX.
  rewrite (Nat.div_mod_eq 169807926 1048576).
  rewrite D78sshuY, M78sshuY.
  rewrite <- Nat.add_assoc.
  rewrite (E78sshu).
  reflexivity.
Qed.
Lemma REP78hu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 169807926 ++ w
  = (1, 1) :: repeat (1, 2) 169807928 ++ w.
Proof. intro w. rewrite NUM78sshu. reflexivity. Qed.
Lemma NUM78thu1 : 85246445 = S (S (S 85246442)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thu2 : 10388089 = S 10388088.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thu3 : 85246443 = S 85246442.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshv : 10388089 = S (S 10388087).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10388087 ++ w
  = (1, 1) :: repeat (1, 2) 10388089 ++ w.
Proof. intro w. rewrite NUM78sshv. reflexivity. Qed.
Lemma NUM78thv1 : 7022460 = S (S (S 7022457)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thv2 : 1186576 = S 1186575.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thv3 : 7022458 = S 7022457.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshw : 1186576 = S (S 1186574).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1186574 ++ w
  = (1, 1) :: repeat (1, 2) 1186576 ++ w.
Proof. intro w. rewrite NUM78sshw. reflexivity. Qed.
Lemma NUM78thw1 : 169485 = S (S (S 169482)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thw2 : 29793 = S 29792.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thw3 : 169483 = S 169482.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshx : 20776182 = S (S 20776180).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20776180 ++ w
  = (1, 1) :: repeat (1, 2) 20776182 ++ w.
Proof. intro w. rewrite NUM78sshx. reflexivity. Qed.
Lemma NUM78thx1 : 15037394 = S (S (S 15037391)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thx2 : 2483051 = S 2483050.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thx3 : 15037392 = S 15037391.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshy : 2483051 = S (S 2483049).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hy : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2483049 ++ w
  = (1, 1) :: repeat (1, 2) 2483051 ++ w.
Proof. intro w. rewrite NUM78sshy. reflexivity. Qed.
Lemma NUM78thy1 : 1253992 = S (S (S 1253989)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thy2 : 34415 = S 34414.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thy3 : 1253990 = S 1253989.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78sshz : 303492 = S (S 303490).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78hz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 303490 ++ w
  = (1, 1) :: repeat (1, 2) 303492 ++ w.
Proof. intro w. rewrite NUM78sshz. reflexivity. Qed.
Lemma NUM78thz1 : 187574 = S (S (S 187571)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thz2 : 25718 = S 25717.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78thz3 : 187572 = S 187571.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssia : 4966106 = S (S 4966104).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ia : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4966104 ++ w
  = (1, 1) :: repeat (1, 2) 4966106 ++ w.
Proof. intro w. rewrite NUM78ssia. reflexivity. Qed.
Lemma NUM78tia1 : 2648208 = S (S (S 2648205)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tia2 : 606987 = S 606986.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tia3 : 2648206 = S 2648205.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssib : 606987 = S (S 606985).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ib : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 606985 ++ w
  = (1, 1) :: repeat (1, 2) 606987 ++ w.
Proof. intro w. rewrite NUM78ssib. reflexivity. Qed.
Lemma NUM78tib1 : 336745 = S (S (S 336742)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tib2 : 115095 = S 115094.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tib3 : 336743 = S 336742.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssicX : 2368696912 = 1048576 * 2258 + 1012304.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssicX : 1012304 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssicX : 2368696912 / 1048576 = 2258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssicX E78ssicX). Qed.
Lemma M78ssicX : 2368696912 mod 1048576 = 1012304.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssicX E78ssicX). Qed.
Lemma E78ssicY : 2368696910 = 1048576 * 2258 + 1012302.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssicY : 1012302 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssicY : 2368696910 / 1048576 = 2258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssicY E78ssicY). Qed.
Lemma M78ssicY : 2368696910 mod 1048576 = 1012302.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssicY E78ssicY). Qed.
Lemma E78ssic : 1012302 + 2 = 1012304.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssic : 2368696912 = S (S 2368696910).
Proof.
  rewrite <- (ADD2S 2368696910).
  rewrite (Nat.div_mod_eq 2368696912 1048576) at 1.
  rewrite D78ssicX, M78ssicX.
  rewrite (Nat.div_mod_eq 2368696910 1048576).
  rewrite D78ssicY, M78ssicY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssic).
  reflexivity.
Qed.
Lemma REP78ic : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2368696910 ++ w
  = (1, 1) :: repeat (1, 2) 2368696912 ++ w.
Proof. intro w. rewrite NUM78ssic. reflexivity. Qed.
Lemma NUM78tic1 : 1368014613 = S (S (S 1368014610)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tic2 : 362533757 = S 362533756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tic3 : 1368014611 = S 1368014610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssidX : 362533757 = 1048576 * 345 + 775037.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssidX : 775037 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssidX : 362533757 / 1048576 = 345.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssidX E78ssidX). Qed.
Lemma M78ssidX : 362533757 mod 1048576 = 775037.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssidX E78ssidX). Qed.
Lemma E78ssidY : 362533755 = 1048576 * 345 + 775035.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssidY : 775035 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssidY : 362533755 / 1048576 = 345.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssidY E78ssidY). Qed.
Lemma M78ssidY : 362533755 mod 1048576 = 775035.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssidY E78ssidY). Qed.
Lemma E78ssid : 775035 + 2 = 775037.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssid : 362533757 = S (S 362533755).
Proof.
  rewrite <- (ADD2S 362533755).
  rewrite (Nat.div_mod_eq 362533757 1048576) at 1.
  rewrite D78ssidX, M78ssidX.
  rewrite (Nat.div_mod_eq 362533755 1048576).
  rewrite D78ssidY, M78ssidY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssid).
  reflexivity.
Qed.
Lemma REP78id : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 362533755 ++ w
  = (1, 1) :: repeat (1, 2) 362533757 ++ w.
Proof. intro w. rewrite NUM78ssid. reflexivity. Qed.
Lemma NUM78tid1 : 211360296 = S (S (S 211360293)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tid2 : 20915257 = S 20915256.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tid3 : 211360294 = S 211360293.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssie : 20915257 = S (S 20915255).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ie : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20915255 ++ w
  = (1, 1) :: repeat (1, 2) 20915257 ++ w.
Proof. intro w. rewrite NUM78ssie. reflexivity. Qed.
Lemma NUM78tie1 : 9932215 = S (S (S 9932212)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tie2 : 6400337 = S 6400336.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tie3 : 9932213 = S 9932212.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78ssifX : 51762732 = 1048576 * 49 + 382508.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssifX : 382508 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssifX : 51762732 / 1048576 = 49.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssifX E78ssifX). Qed.
Lemma M78ssifX : 51762732 mod 1048576 = 382508.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssifX E78ssifX). Qed.
Lemma E78ssifY : 51762730 = 1048576 * 49 + 382506.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78ssifY : 382506 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78ssifY : 51762730 / 1048576 = 49.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78ssifY E78ssifY). Qed.
Lemma M78ssifY : 51762730 mod 1048576 = 382506.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78ssifY E78ssifY). Qed.
Lemma E78ssif : 382506 + 2 = 382508.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM78ssif : 51762732 = S (S 51762730).
Proof.
  rewrite <- (ADD2S 51762730).
  rewrite (Nat.div_mod_eq 51762732 1048576) at 1.
  rewrite D78ssifX, M78ssifX.
  rewrite (Nat.div_mod_eq 51762730 1048576).
  rewrite D78ssifY, M78ssifY.
  rewrite <- Nat.add_assoc.
  rewrite (E78ssif).
  reflexivity.
Qed.
Lemma REP78if : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 51762730 ++ w
  = (1, 1) :: repeat (1, 2) 51762732 ++ w.
Proof. intro w. rewrite NUM78ssif. reflexivity. Qed.
Lemma NUM78tif1 : 27315594 = S (S (S 27315591)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tif2 : 1320529 = S 1320528.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tif3 : 27315592 = S 27315591.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssig : 1320529 = S (S 1320527).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ig : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1320527 ++ w
  = (1, 1) :: repeat (1, 2) 1320529 ++ w.
Proof. intro w. rewrite NUM78ssig. reflexivity. Qed.
Lemma NUM78tig1 : 837181 = S (S (S 837178)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tig2 : 142116 = S 142115.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tig3 : 837179 = S 837178.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssih : 3194008 = S (S 3194006).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ih : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3194006 ++ w
  = (1, 1) :: repeat (1, 2) 3194008 ++ w.
Proof. intro w. rewrite NUM78ssih. reflexivity. Qed.
Lemma NUM78tih1 : 1628007 = S (S (S 1628004)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tih2 : 156653 = S 156652.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tih3 : 1628005 = S 1628004.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssii : 315024 = S (S 315022).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ii : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 315022 ++ w
  = (1, 1) :: repeat (1, 2) 315024 ++ w.
Proof. intro w. rewrite NUM78ssii. reflexivity. Qed.
Lemma NUM78tii1 : 157912 = S (S (S 157909)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tii2 : 223 = S 222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tii3 : 157910 = S 157909.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssij : 7072668 = S (S 7072666).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ij : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7072666 ++ w
  = (1, 1) :: repeat (1, 2) 7072668 ++ w.
Proof. intro w. rewrite NUM78ssij. reflexivity. Qed.
Lemma NUM78tij1 : 3824060 = S (S (S 3824057)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tij2 : 390019 = S 390018.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tij3 : 3824058 = S 3824057.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssik : 390019 = S (S 390017).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78ik : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 390017 ++ w
  = (1, 1) :: repeat (1, 2) 390019 ++ w.
Proof. intro w. rewrite NUM78ssik. reflexivity. Qed.
Lemma NUM78tik1 : 46071 = S (S (S 46068)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tik2 : 25743 = S 25742.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78tik3 : 46069 = S 46068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78ssil : 826112 = S (S 826110).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP78il : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 826110 ++ w
  = (1, 1) :: repeat (1, 2) 826112 ++ w.
Proof. intro w. rewrite NUM78ssil. reflexivity. Qed.
Lemma NUM78til1 : 415762 = S (S (S 415759)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78til2 : 6511 = S 6510.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM78til3 : 415760 = S 415759.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
