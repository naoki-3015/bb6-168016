Require Import List Arith Lia.
Require Import Grind43h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE75 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen75.py).   *)
Lemma E75ssaX : 4258174892344 = 1048576 * 4060912 + 31032.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssaX : 31032 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssaX : 4258174892344 / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssaX E75ssaX). Qed.
Lemma M75ssaX : 4258174892344 mod 1048576 = 31032.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssaX E75ssaX). Qed.
Lemma E75ssaY : 4258174892342 = 1048576 * 4060912 + 31030.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssaY : 31030 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssaY : 4258174892342 / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssaY E75ssaY). Qed.
Lemma M75ssaY : 4258174892342 mod 1048576 = 31030.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssaY E75ssaY). Qed.
Lemma E75ssa : 31030 + 2 = 31032.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssa : 4258174892344 = S (S 4258174892342).
Proof.
  rewrite <- (ADD2S 4258174892342).
  rewrite (Nat.div_mod_eq 4258174892344 1048576) at 1.
  rewrite D75ssaX, M75ssaX.
  rewrite (Nat.div_mod_eq 4258174892342 1048576).
  rewrite D75ssaY, M75ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssa).
  reflexivity.
Qed.
Lemma REP75a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4258174892342 ++ w
  = (1, 1) :: repeat (1, 2) 4258174892344 ++ w.
Proof. intro w. rewrite NUM75ssa. reflexivity. Qed.
Lemma NUM75ta1 : 2511496264362 = S (S (S 2511496264359)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ta2 : 365382682191 = S 365382682190.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ta3 : 2511496264360 = S 2511496264359.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbX : 365382682191 = 1048576 * 348456 + 83535.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbX : 83535 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbX : 365382682191 / 1048576 = 348456.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbX E75ssbX). Qed.
Lemma M75ssbX : 365382682191 mod 1048576 = 83535.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbX E75ssbX). Qed.
Lemma E75ssbY : 365382682189 = 1048576 * 348456 + 83533.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbY : 83533 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbY : 365382682189 / 1048576 = 348456.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbY E75ssbY). Qed.
Lemma M75ssbY : 365382682189 mod 1048576 = 83533.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbY E75ssbY). Qed.
Lemma E75ssb : 83533 + 2 = 83535.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssb : 365382682191 = S (S 365382682189).
Proof.
  rewrite <- (ADD2S 365382682189).
  rewrite (Nat.div_mod_eq 365382682191 1048576) at 1.
  rewrite D75ssbX, M75ssbX.
  rewrite (Nat.div_mod_eq 365382682189 1048576).
  rewrite D75ssbY, M75ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssb).
  reflexivity.
Qed.
Lemma REP75b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 365382682189 ++ w
  = (1, 1) :: repeat (1, 2) 365382682191 ++ w.
Proof. intro w. rewrite NUM75ssb. reflexivity. Qed.
Lemma NUM75tb1 : 33216218060 = S (S (S 33216218057)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tb2 : 5775072811 = S 5775072810.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tb3 : 33216218058 = S 33216218057.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sscX : 5775072811 = 1048576 * 5507 + 564779.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscX : 564779 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscX : 5775072811 / 1048576 = 5507.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscX E75sscX). Qed.
Lemma M75sscX : 5775072811 mod 1048576 = 564779.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscX E75sscX). Qed.
Lemma E75sscY : 5775072809 = 1048576 * 5507 + 564777.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscY : 564777 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscY : 5775072809 / 1048576 = 5507.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscY E75sscY). Qed.
Lemma M75sscY : 5775072809 mod 1048576 = 564777.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscY E75sscY). Qed.
Lemma E75ssc : 564777 + 2 = 564779.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssc : 5775072811 = S (S 5775072809).
Proof.
  rewrite <- (ADD2S 5775072809).
  rewrite (Nat.div_mod_eq 5775072811 1048576) at 1.
  rewrite D75sscX, M75sscX.
  rewrite (Nat.div_mod_eq 5775072809 1048576).
  rewrite D75sscY, M75sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssc).
  reflexivity.
Qed.
Lemma REP75c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5775072809 ++ w
  = (1, 1) :: repeat (1, 2) 5775072811 ++ w.
Proof. intro w. rewrite NUM75ssc. reflexivity. Qed.
Lemma NUM75tc1 : 970205085 = S (S (S 970205082)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tc2 : 143429394 = S 143429393.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tc3 : 970205083 = S 970205082.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssdX : 143429394 = 1048576 * 136 + 823058.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdX : 823058 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdX : 143429394 / 1048576 = 136.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdX E75ssdX). Qed.
Lemma M75ssdX : 143429394 mod 1048576 = 823058.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdX E75ssdX). Qed.
Lemma E75ssdY : 143429392 = 1048576 * 136 + 823056.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdY : 823056 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdY : 143429392 / 1048576 = 136.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdY E75ssdY). Qed.
Lemma M75ssdY : 143429392 mod 1048576 = 823056.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdY E75ssdY). Qed.
Lemma E75ssd : 823056 + 2 = 823058.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssd : 143429394 = S (S 143429392).
Proof.
  rewrite <- (ADD2S 143429392).
  rewrite (Nat.div_mod_eq 143429394 1048576) at 1.
  rewrite D75ssdX, M75ssdX.
  rewrite (Nat.div_mod_eq 143429392 1048576).
  rewrite D75ssdY, M75ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssd).
  reflexivity.
Qed.
Lemma REP75d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 143429392 ++ w
  = (1, 1) :: repeat (1, 2) 143429394 ++ w.
Proof. intro w. rewrite NUM75ssd. reflexivity. Qed.
Lemma NUM75td1 : 17561407 = S (S (S 17561404)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75td2 : 3241267 = S 3241266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75td3 : 17561405 = S 17561404.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sse : 3241267 = S (S 3241265).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3241265 ++ w
  = (1, 1) :: repeat (1, 2) 3241267 ++ w.
Proof. intro w. rewrite NUM75sse. reflexivity. Qed.
Lemma NUM75te1 : 1809749 = S (S (S 1809746)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75te2 : 382963 = S 382962.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75te3 : 1809747 = S 1809746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssf : 382963 = S (S 382961).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 382961 ++ w
  = (1, 1) :: repeat (1, 2) 382963 ++ w.
Proof. intro w. rewrite NUM75ssf. reflexivity. Qed.
Lemma NUM75tf1 : 217353 = S (S (S 217350)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tf2 : 55727 = S 55726.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tf3 : 217351 = S 217350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssgX : 297937662 = 1048576 * 284 + 142078.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssgX : 142078 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssgX : 297937662 / 1048576 = 284.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssgX E75ssgX). Qed.
Lemma M75ssgX : 297937662 mod 1048576 = 142078.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssgX E75ssgX). Qed.
Lemma E75ssgY : 297937660 = 1048576 * 284 + 142076.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssgY : 142076 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssgY : 297937660 / 1048576 = 284.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssgY E75ssgY). Qed.
Lemma M75ssgY : 297937660 mod 1048576 = 142076.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssgY E75ssgY). Qed.
Lemma E75ssg : 142076 + 2 = 142078.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssg : 297937662 = S (S 297937660).
Proof.
  rewrite <- (ADD2S 297937660).
  rewrite (Nat.div_mod_eq 297937662 1048576) at 1.
  rewrite D75ssgX, M75ssgX.
  rewrite (Nat.div_mod_eq 297937660 1048576).
  rewrite D75ssgY, M75ssgY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssg).
  reflexivity.
Qed.
Lemma REP75g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 297937660 ++ w
  = (1, 1) :: repeat (1, 2) 297937662 ++ w.
Proof. intro w. rewrite NUM75ssg. reflexivity. Qed.
Lemma NUM75tg1 : 150955752 = S (S (S 150955749)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tg2 : 4113093 = S 4113092.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tg3 : 150955750 = S 150955749.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssh : 4113093 = S (S 4113091).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4113091 ++ w
  = (1, 1) :: repeat (1, 2) 4113093 ++ w.
Proof. intro w. rewrite NUM75ssh. reflexivity. Qed.
Lemma NUM75th1 : 494421 = S (S (S 494418)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75th2 : 67940 = S 67939.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75th3 : 494419 = S 494418.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssi : 8289450 = S (S 8289448).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8289448 ++ w
  = (1, 1) :: repeat (1, 2) 8289450 ++ w.
Proof. intro w. rewrite NUM75ssi. reflexivity. Qed.
Lemma NUM75ti1 : 4446279 = S (S (S 4446276)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ti2 : 168174 = S 168173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ti3 : 4446277 = S 4446276.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssj : 345602 = S (S 345600).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 345600 ++ w
  = (1, 1) :: repeat (1, 2) 345602 ++ w.
Proof. intro w. rewrite NUM75ssj. reflexivity. Qed.
Lemma NUM75tj1 : 173372 = S (S (S 173369)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tj2 : 2620 = S 2619.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tj3 : 173370 = S 173369.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssk : 691208 = S (S 691206).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 691206 ++ w
  = (1, 1) :: repeat (1, 2) 691208 ++ w.
Proof. intro w. rewrite NUM75ssk. reflexivity. Qed.
Lemma NUM75tk1 : 421909 = S (S (S 421906)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tk2 : 55223 = S 55222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tk3 : 421907 = S 421906.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssl : 18615208 = S (S 18615206).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18615206 ++ w
  = (1, 1) :: repeat (1, 2) 18615208 ++ w.
Proof. intro w. rewrite NUM75ssl. reflexivity. Qed.
Lemma NUM75tl1 : 9730640 = S (S (S 9730637)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tl2 : 947244 = S 947243.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tl3 : 9730638 = S 9730637.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssm : 947244 = S (S 947242).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 947242 ++ w
  = (1, 1) :: repeat (1, 2) 947244 ++ w.
Proof. intro w. rewrite NUM75ssm. reflexivity. Qed.
Lemma NUM75tm1 : 174164 = S (S (S 174161)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tm2 : 29128 = S 29127.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tm3 : 174162 = S 174161.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssn : 1894492 = S (S 1894490).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1894490 ++ w
  = (1, 1) :: repeat (1, 2) 1894492 ++ w.
Proof. intro w. rewrite NUM75ssn. reflexivity. Qed.
Lemma NUM75tn1 : 1063149 = S (S (S 1063146)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tn2 : 59537 = S 59536.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tn3 : 1063147 = S 1063146.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sso : 238160 = S (S 238158).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 238158 ++ w
  = (1, 1) :: repeat (1, 2) 238160 ++ w.
Proof. intro w. rewrite NUM75sso. reflexivity. Qed.
Lemma NUM75to1 : 121487 = S (S (S 121484)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75to2 : 46511 = S 46510.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75to3 : 121485 = S 121484.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssp : 37230420 = S (S 37230418).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 37230418 ++ w
  = (1, 1) :: repeat (1, 2) 37230420 ++ w.
Proof. intro w. rewrite NUM75ssp. reflexivity. Qed.
Lemma NUM75tp1 : 22662371 = S (S (S 22662368)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tp2 : 4018579 = S 4018578.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tp3 : 22662369 = S 22662368.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssq : 4018579 = S (S 4018577).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4018577 ++ w
  = (1, 1) :: repeat (1, 2) 4018579 ++ w.
Proof. intro w. rewrite NUM75ssq. reflexivity. Qed.
Lemma NUM75tq1 : 2399278 = S (S (S 2399275)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tq2 : 332440 = S 332439.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tq3 : 2399276 = S 2399275.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssr : 332440 = S (S 332438).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 332438 ++ w
  = (1, 1) :: repeat (1, 2) 332440 ++ w.
Proof. intro w. rewrite NUM75ssr. reflexivity. Qed.
Lemma NUM75tr1 : 68383 = S (S (S 68380)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tr2 : 13743 = S 13742.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tr3 : 68381 = S 68380.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sss : 705778 = S (S 705776).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 705776 ++ w
  = (1, 1) :: repeat (1, 2) 705778 ++ w.
Proof. intro w. rewrite NUM75sss. reflexivity. Qed.
Lemma NUM75ts1 : 364236 = S (S (S 364233)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ts2 : 15906 = S 15905.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ts3 : 364234 = S 364233.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sstX : 730765364386 = 1048576 * 696912 + 167074.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sstX : 167074 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sstX : 730765364386 / 1048576 = 696912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sstX E75sstX). Qed.
Lemma M75sstX : 730765364386 mod 1048576 = 167074.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sstX E75sstX). Qed.
Lemma E75sstY : 730765364384 = 1048576 * 696912 + 167072.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sstY : 167072 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sstY : 730765364384 / 1048576 = 696912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sstY E75sstY). Qed.
Lemma M75sstY : 730765364384 mod 1048576 = 167072.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sstY E75sstY). Qed.
Lemma E75sst : 167072 + 2 = 167074.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75sst : 730765364386 = S (S 730765364384).
Proof.
  rewrite <- (ADD2S 730765364384).
  rewrite (Nat.div_mod_eq 730765364386 1048576) at 1.
  rewrite D75sstX, M75sstX.
  rewrite (Nat.div_mod_eq 730765364384 1048576).
  rewrite D75sstY, M75sstY.
  rewrite <- Nat.add_assoc.
  rewrite (E75sst).
  reflexivity.
Qed.
Lemma REP75t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 730765364384 ++ w
  = (1, 1) :: repeat (1, 2) 730765364386 ++ w.
Proof. intro w. rewrite NUM75sst. reflexivity. Qed.
Lemma NUM75tt1 : 387048754626 = S (S (S 387048754623)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tt2 : 11637616593 = S 11637616592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tt3 : 387048754624 = S 387048754623.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssuX : 11637616593 = 1048576 * 11098 + 520145.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssuX : 520145 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssuX : 11637616593 / 1048576 = 11098.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssuX E75ssuX). Qed.
Lemma M75ssuX : 11637616593 mod 1048576 = 520145.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssuX E75ssuX). Qed.
Lemma E75ssuY : 11637616591 = 1048576 * 11098 + 520143.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssuY : 520143 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssuY : 11637616591 / 1048576 = 11098.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssuY E75ssuY). Qed.
Lemma M75ssuY : 11637616591 mod 1048576 = 520143.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssuY E75ssuY). Qed.
Lemma E75ssu : 520143 + 2 = 520145.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssu : 11637616593 = S (S 11637616591).
Proof.
  rewrite <- (ADD2S 11637616591).
  rewrite (Nat.div_mod_eq 11637616593 1048576) at 1.
  rewrite D75ssuX, M75ssuX.
  rewrite (Nat.div_mod_eq 11637616591 1048576).
  rewrite D75ssuY, M75ssuY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssu).
  reflexivity.
Qed.
Lemma REP75u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11637616591 ++ w
  = (1, 1) :: repeat (1, 2) 11637616593 ++ w.
Proof. intro w. rewrite NUM75ssu. reflexivity. Qed.
Lemma NUM75tu1 : 6370948139 = S (S (S 6370948136)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tu2 : 312397063 = S 312397062.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tu3 : 6370948137 = S 6370948136.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssvX : 312397063 = 1048576 * 297 + 969991.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssvX : 969991 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssvX : 312397063 / 1048576 = 297.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssvX E75ssvX). Qed.
Lemma M75ssvX : 312397063 mod 1048576 = 969991.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssvX E75ssvX). Qed.
Lemma E75ssvY : 312397061 = 1048576 * 297 + 969989.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssvY : 969989 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssvY : 312397061 / 1048576 = 297.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssvY E75ssvY). Qed.
Lemma M75ssvY : 312397061 mod 1048576 = 969989.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssvY E75ssvY). Qed.
Lemma E75ssv : 969989 + 2 = 969991.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssv : 312397063 = S (S 312397061).
Proof.
  rewrite <- (ADD2S 312397061).
  rewrite (Nat.div_mod_eq 312397063 1048576) at 1.
  rewrite D75ssvX, M75ssvX.
  rewrite (Nat.div_mod_eq 312397061 1048576).
  rewrite D75ssvY, M75ssvY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssv).
  reflexivity.
Qed.
Lemma REP75v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 312397061 ++ w
  = (1, 1) :: repeat (1, 2) 312397063 ++ w.
Proof. intro w. rewrite NUM75ssv. reflexivity. Qed.
Lemma NUM75tv1 : 89086053 = S (S (S 89086050)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tv2 : 45267582 = S 45267581.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tv3 : 89086051 = S 89086050.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sswX : 713880182 = 1048576 * 680 + 848502.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sswX : 848502 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sswX : 713880182 / 1048576 = 680.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sswX E75sswX). Qed.
Lemma M75sswX : 713880182 mod 1048576 = 848502.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sswX E75sswX). Qed.
Lemma E75sswY : 713880180 = 1048576 * 680 + 848500.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sswY : 848500 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sswY : 713880180 / 1048576 = 680.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sswY E75sswY). Qed.
Lemma M75sswY : 713880180 mod 1048576 = 848500.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sswY E75sswY). Qed.
Lemma E75ssw : 848500 + 2 = 848502.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssw : 713880182 = S (S 713880180).
Proof.
  rewrite <- (ADD2S 713880180).
  rewrite (Nat.div_mod_eq 713880182 1048576) at 1.
  rewrite D75sswX, M75sswX.
  rewrite (Nat.div_mod_eq 713880180 1048576).
  rewrite D75sswY, M75sswY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssw).
  reflexivity.
Qed.
Lemma REP75w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 713880180 ++ w
  = (1, 1) :: repeat (1, 2) 713880182 ++ w.
Proof. intro w. rewrite NUM75ssw. reflexivity. Qed.
Lemma NUM75tw1 : 357664645 = S (S (S 357664642)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tw2 : 4341416 = S 4341415.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tw3 : 357664643 = S 357664642.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssx : 4341416 = S (S 4341414).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4341414 ++ w
  = (1, 1) :: repeat (1, 2) 4341416 ++ w.
Proof. intro w. rewrite NUM75ssx. reflexivity. Qed.
Lemma NUM75tx1 : 1411559 = S (S (S 1411556)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tx2 : 846079 = S 846078.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tx3 : 1411557 = S 1411556.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssy : 10094394 = S (S 10094392).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10094392 ++ w
  = (1, 1) :: repeat (1, 2) 10094394 ++ w.
Proof. intro w. rewrite NUM75ssy. reflexivity. Qed.
Lemma NUM75ty1 : 5187495 = S (S (S 5187492)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ty2 : 132251 = S 132250.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ty3 : 5187493 = S 5187492.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssz : 264506 = S (S 264504).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 264504 ++ w
  = (1, 1) :: repeat (1, 2) 264506 ++ w.
Proof. intro w. rewrite NUM75ssz. reflexivity. Qed.
Lemma NUM75tz1 : 185682 = S (S (S 185679)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tz2 : 35897 = S 35896.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tz3 : 185680 = S 185679.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssaa : 529016 = S (S 529014).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 529014 ++ w
  = (1, 1) :: repeat (1, 2) 529016 ++ w.
Proof. intro w. rewrite NUM75ssaa. reflexivity. Qed.
Lemma NUM75taa1 : 378391 = S (S (S 378388)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taa2 : 75069 = S 75068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taa3 : 378389 = S 378388.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssab : 1286286 = S (S 1286284).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ab : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1286284 ++ w
  = (1, 1) :: repeat (1, 2) 1286286 ++ w.
Proof. intro w. rewrite NUM75ssab. reflexivity. Qed.
Lemma NUM75tab1 : 693420 = S (S (S 693417)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tab2 : 96065 = S 96064.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tab3 : 693418 = S 693417.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssac : 195636 = S (S 195634).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ac : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 195634 ++ w
  = (1, 1) :: repeat (1, 2) 195636 ++ w.
Proof. intro w. rewrite NUM75ssac. reflexivity. Qed.
Lemma NUM75tac1 : 103157 = S (S (S 103154)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tac2 : 4632 = S 4631.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tac3 : 103155 = S 103154.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssad : 20952160 = S (S 20952158).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ad : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20952158 ++ w
  = (1, 1) :: repeat (1, 2) 20952160 ++ w.
Proof. intro w. rewrite NUM75ssad. reflexivity. Qed.
Lemma NUM75tad1 : 12666970 = S (S (S 12666967)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tad2 : 1396299 = S 1396298.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tad3 : 12666968 = S 12666967.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssae : 1396299 = S (S 1396297).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ae : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1396297 ++ w
  = (1, 1) :: repeat (1, 2) 1396299 ++ w.
Proof. intro w. rewrite NUM75ssae. reflexivity. Qed.
Lemma NUM75tae1 : 427481 = S (S (S 427478)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tae2 : 234156 = S 234155.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tae3 : 427479 = S 427478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssaf : 3220082 = S (S 3220080).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75af : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3220080 ++ w
  = (1, 1) :: repeat (1, 2) 3220082 ++ w.
Proof. intro w. rewrite NUM75ssaf. reflexivity. Qed.
Lemma NUM75taf1 : 1630455 = S (S (S 1630452)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taf2 : 26748 = S 26747.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taf3 : 1630453 = S 1630452.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssag : 261414 = S (S 261412).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ag : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 261412 ++ w
  = (1, 1) :: repeat (1, 2) 261414 ++ w.
Proof. intro w. rewrite NUM75ssag. reflexivity. Qed.
Lemma NUM75tag1 : 142602 = S (S (S 142599)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tag2 : 16802 = S 16801.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tag3 : 142600 = S 142599.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssahX : 41904324 = 1048576 * 39 + 1009860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssahX : 1009860 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssahX : 41904324 / 1048576 = 39.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssahX E75ssahX). Qed.
Lemma M75ssahX : 41904324 mod 1048576 = 1009860.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssahX E75ssahX). Qed.
Lemma E75ssahY : 41904322 = 1048576 * 39 + 1009858.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssahY : 1009858 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssahY : 41904322 / 1048576 = 39.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssahY E75ssahY). Qed.
Lemma M75ssahY : 41904322 mod 1048576 = 1009858.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssahY E75ssahY). Qed.
Lemma E75ssah : 1009858 + 2 = 1009860.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssah : 41904324 = S (S 41904322).
Proof.
  rewrite <- (ADD2S 41904322).
  rewrite (Nat.div_mod_eq 41904324 1048576) at 1.
  rewrite D75ssahX, M75ssahX.
  rewrite (Nat.div_mod_eq 41904322 1048576).
  rewrite D75ssahY, M75ssahY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssah).
  reflexivity.
Qed.
Lemma REP75ah : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 41904322 ++ w
  = (1, 1) :: repeat (1, 2) 41904324 ++ w.
Proof. intro w. rewrite NUM75ssah. reflexivity. Qed.
Lemma NUM75tah1 : 24386363 = S (S (S 24386360)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tah2 : 7154081 = S 7154080.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tah3 : 24386361 = S 24386360.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssai : 7154081 = S (S 7154079).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ai : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7154079 ++ w
  = (1, 1) :: repeat (1, 2) 7154081 ++ w.
Proof. intro w. rewrite NUM75ssai. reflexivity. Qed.
Lemma NUM75tai1 : 3742914 = S (S (S 3742911)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tai2 : 295195 = S 295194.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tai3 : 3742912 = S 3742911.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssaj : 295195 = S (S 295193).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75aj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 295193 ++ w
  = (1, 1) :: repeat (1, 2) 295195 ++ w.
Proof. intro w. rewrite NUM75ssaj. reflexivity. Qed.
Lemma NUM75taj1 : 81177 = S (S (S 81174)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taj2 : 44806 = S 44805.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taj3 : 81175 = S 81174.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssak : 671570 = S (S 671568).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ak : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 671568 ++ w
  = (1, 1) :: repeat (1, 2) 671570 ++ w.
Proof. intro w. rewrite NUM75ssak. reflexivity. Qed.
Lemma NUM75tak1 : 340001 = S (S (S 339998)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tak2 : 5289 = S 5288.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tak3 : 339999 = S 339998.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssalX : 93886850 = 1048576 * 89 + 563586.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssalX : 563586 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssalX : 93886850 / 1048576 = 89.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssalX E75ssalX). Qed.
Lemma M75ssalX : 93886850 mod 1048576 = 563586.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssalX E75ssalX). Qed.
Lemma E75ssalY : 93886848 = 1048576 * 89 + 563584.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssalY : 563584 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssalY : 93886848 / 1048576 = 89.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssalY E75ssalY). Qed.
Lemma M75ssalY : 93886848 mod 1048576 = 563584.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssalY E75ssalY). Qed.
Lemma E75ssal : 563584 + 2 = 563586.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssal : 93886850 = S (S 93886848).
Proof.
  rewrite <- (ADD2S 93886848).
  rewrite (Nat.div_mod_eq 93886850 1048576) at 1.
  rewrite D75ssalX, M75ssalX.
  rewrite (Nat.div_mod_eq 93886848 1048576).
  rewrite D75ssalY, M75ssalY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssal).
  reflexivity.
Qed.
Lemma REP75al : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 93886848 ++ w
  = (1, 1) :: repeat (1, 2) 93886850 ++ w.
Proof. intro w. rewrite NUM75ssal. reflexivity. Qed.
Lemma NUM75tal1 : 56212490 = S (S (S 56212487)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tal2 : 8963460 = S 8963459.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tal3 : 56212488 = S 56212487.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssam : 8963460 = S (S 8963458).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75am : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8963458 ++ w
  = (1, 1) :: repeat (1, 2) 8963460 ++ w.
Proof. intro w. rewrite NUM75ssam. reflexivity. Qed.
Lemma NUM75tam1 : 1510673 = S (S (S 1510670)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tam2 : 776564 = S 776563.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tam3 : 1510671 = S 1510670.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssanX : 1443066714 = 1048576 * 1376 + 226138.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssanX : 226138 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssanX : 1443066714 / 1048576 = 1376.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssanX E75ssanX). Qed.
Lemma M75ssanX : 1443066714 mod 1048576 = 226138.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssanX E75ssanX). Qed.
Lemma E75ssanY : 1443066712 = 1048576 * 1376 + 226136.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssanY : 226136 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssanY : 1443066712 / 1048576 = 1376.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssanY E75ssanY). Qed.
Lemma M75ssanY : 1443066712 mod 1048576 = 226136.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssanY E75ssanY). Qed.
Lemma E75ssan : 226136 + 2 = 226138.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssan : 1443066714 = S (S 1443066712).
Proof.
  rewrite <- (ADD2S 1443066712).
  rewrite (Nat.div_mod_eq 1443066714 1048576) at 1.
  rewrite D75ssanX, M75ssanX.
  rewrite (Nat.div_mod_eq 1443066712 1048576).
  rewrite D75ssanY, M75ssanY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssan).
  reflexivity.
Qed.
Lemma REP75an : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1443066712 ++ w
  = (1, 1) :: repeat (1, 2) 1443066714 ++ w.
Proof. intro w. rewrite NUM75ssan. reflexivity. Qed.
Lemma NUM75tan1 : 901653886 = S (S (S 901653883)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tan2 : 132172417 = S 132172416.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tan3 : 901653884 = S 901653883.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssaoX : 132172417 = 1048576 * 126 + 51841.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssaoX : 51841 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssaoX : 132172417 / 1048576 = 126.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssaoX E75ssaoX). Qed.
Lemma M75ssaoX : 132172417 mod 1048576 = 51841.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssaoX E75ssaoX). Qed.
Lemma E75ssaoY : 132172415 = 1048576 * 126 + 51839.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssaoY : 51839 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssaoY : 132172415 / 1048576 = 126.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssaoY E75ssaoY). Qed.
Lemma M75ssaoY : 132172415 mod 1048576 = 51839.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssaoY E75ssaoY). Qed.
Lemma E75ssao : 51839 + 2 = 51841.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssao : 132172417 = S (S 132172415).
Proof.
  rewrite <- (ADD2S 132172415).
  rewrite (Nat.div_mod_eq 132172417 1048576) at 1.
  rewrite D75ssaoX, M75ssaoX.
  rewrite (Nat.div_mod_eq 132172415 1048576).
  rewrite D75ssaoY, M75ssaoY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssao).
  reflexivity.
Qed.
Lemma REP75ao : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 132172415 ++ w
  = (1, 1) :: repeat (1, 2) 132172417 ++ w.
Proof. intro w. rewrite NUM75ssao. reflexivity. Qed.
Lemma NUM75tao1 : 19437595 = S (S (S 19437592)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tao2 : 9740024 = S 9740023.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tao3 : 19437593 = S 19437592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssapX : 283782432 = 1048576 * 270 + 666912.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssapX : 666912 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssapX : 283782432 / 1048576 = 270.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssapX E75ssapX). Qed.
Lemma M75ssapX : 283782432 mod 1048576 = 666912.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssapX E75ssapX). Qed.
Lemma E75ssapY : 283782430 = 1048576 * 270 + 666910.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssapY : 666910 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssapY : 283782430 / 1048576 = 270.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssapY E75ssapY). Qed.
Lemma M75ssapY : 283782430 mod 1048576 = 666910.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssapY E75ssapY). Qed.
Lemma E75ssap : 666910 + 2 = 666912.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssap : 283782432 = S (S 283782430).
Proof.
  rewrite <- (ADD2S 283782430).
  rewrite (Nat.div_mod_eq 283782432 1048576) at 1.
  rewrite D75ssapX, M75ssapX.
  rewrite (Nat.div_mod_eq 283782430 1048576).
  rewrite D75ssapY, M75ssapY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssap).
  reflexivity.
Qed.
Lemma REP75ap : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 283782430 ++ w
  = (1, 1) :: repeat (1, 2) 283782432 ++ w.
Proof. intro w. rewrite NUM75ssap. reflexivity. Qed.
Lemma NUM75tap1 : 141912441 = S (S (S 141912438)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tap2 : 63760 = S 63759.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tap3 : 141912439 = S 141912438.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssaq : 260196 = S (S 260194).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75aq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 260194 ++ w
  = (1, 1) :: repeat (1, 2) 260196 ++ w.
Proof. intro w. rewrite NUM75ssaq. reflexivity. Qed.
Lemma NUM75taq1 : 160567 = S (S (S 160564)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taq2 : 22975 = S 22974.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taq3 : 160565 = S 160564.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssar : 527504 = S (S 527502).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ar : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 527502 ++ w
  = (1, 1) :: repeat (1, 2) 527504 ++ w.
Proof. intro w. rewrite NUM75ssar. reflexivity. Qed.
Lemma NUM75tar1 : 375416 = S (S (S 375413)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tar2 : 68448 = S 68447.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tar3 : 375414 = S 375413.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssas : 1055012 = S (S 1055010).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75as : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1055010 ++ w
  = (1, 1) :: repeat (1, 2) 1055012 ++ w.
Proof. intro w. rewrite NUM75ssas. reflexivity. Qed.
Lemma NUM75tas1 : 766021 = S (S (S 766018)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tas2 : 138971 = S 138970.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tas3 : 766019 = S 766018.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssat : 2598104 = S (S 2598102).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75at : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2598102 ++ w
  = (1, 1) :: repeat (1, 2) 2598104 ++ w.
Proof. intro w. rewrite NUM75ssat. reflexivity. Qed.
Lemma NUM75tat1 : 1332958 = S (S (S 1332955)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tat2 : 168850 = S 168849.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tat3 : 1332956 = S 1332955.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssau : 364206 = S (S 364204).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75au : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 364204 ++ w
  = (1, 1) :: repeat (1, 2) 364206 ++ w.
Proof. intro w. rewrite NUM75ssau. reflexivity. Qed.
Lemma NUM75tau1 : 185449 = S (S (S 185446)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tau2 : 2587 = S 2586.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tau3 : 185447 = S 185446.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssav : 5196212 = S (S 5196210).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75av : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5196210 ++ w
  = (1, 1) :: repeat (1, 2) 5196212 ++ w.
Proof. intro w. rewrite NUM75ssav. reflexivity. Qed.
Lemma NUM75tav1 : 2864945 = S (S (S 2864942)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tav2 : 823413 = S 823412.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tav3 : 2864943 = S 2864942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssaw : 823413 = S (S 823411).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75aw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 823411 ++ w
  = (1, 1) :: repeat (1, 2) 823413 ++ w.
Proof. intro w. rewrite NUM75ssaw. reflexivity. Qed.
Lemma NUM75taw1 : 416052 = S (S (S 416049)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taw2 : 34934 = S 34933.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taw3 : 416050 = S 416049.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssax : 11610544 = S (S 11610542).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ax : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11610542 ++ w
  = (1, 1) :: repeat (1, 2) 11610544 ++ w.
Proof. intro w. rewrite NUM75ssax. reflexivity. Qed.
Lemma NUM75tax1 : 6843042 = S (S (S 6843039)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tax2 : 1029848 = S 1029847.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tax3 : 6843040 = S 6843039.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssay : 1029848 = S (S 1029846).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ay : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1029846 ++ w
  = (1, 1) :: repeat (1, 2) 1029848 ++ w.
Proof. intro w. rewrite NUM75ssay. reflexivity. Qed.
Lemma NUM75tay1 : 146199 = S (S (S 146196)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tay2 : 93098 = S 93097.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tay3 : 146197 = S 146196.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssaz : 2205898 = S (S 2205896).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75az : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2205896 ++ w
  = (1, 1) :: repeat (1, 2) 2205898 ++ w.
Proof. intro w. rewrite NUM75ssaz. reflexivity. Qed.
Lemma NUM75taz1 : 1122946 = S (S (S 1122943)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taz2 : 11637 = S 11636.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75taz3 : 1122944 = S 1122943.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssba : 225304 = S (S 225302).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ba : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 225302 ++ w
  = (1, 1) :: repeat (1, 2) 225304 ++ w.
Proof. intro w. rewrite NUM75ssba. reflexivity. Qed.
Lemma NUM75tba1 : 136052 = S (S (S 136049)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tba2 : 19535 = S 19534.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tba3 : 136050 = S 136049.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbb : 23221092 = S (S 23221090).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 23221090 ++ w
  = (1, 1) :: repeat (1, 2) 23221092 ++ w.
Proof. intro w. rewrite NUM75ssbb. reflexivity. Qed.
Lemma NUM75tbb1 : 11982089 = S (S (S 11982086)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbb2 : 4411799 = S 4411798.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbb3 : 11982087 = S 11982086.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbc : 4411799 = S (S 4411797).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4411797 ++ w
  = (1, 1) :: repeat (1, 2) 4411799 ++ w.
Proof. intro w. rewrite NUM75ssbc. reflexivity. Qed.
Lemma NUM75tbc1 : 2508335 = S (S (S 2508332)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbc2 : 450611 = S 450610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbc3 : 2508333 = S 2508332.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbd : 450611 = S (S 450609).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 450609 ++ w
  = (1, 1) :: repeat (1, 2) 450611 ++ w.
Proof. intro w. rewrite NUM75ssbd. reflexivity. Qed.
Lemma NUM75tbd1 : 243365 = S (S (S 243362)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbd2 : 88021 = S 88020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbd3 : 243363 = S 243362.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbeX : 24707493404 = 1048576 * 23562 + 945692.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbeX : 945692 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbeX : 24707493404 / 1048576 = 23562.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbeX E75ssbeX). Qed.
Lemma M75ssbeX : 24707493404 mod 1048576 = 945692.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbeX E75ssbeX). Qed.
Lemma E75ssbeY : 24707493402 = 1048576 * 23562 + 945690.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbeY : 945690 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbeY : 24707493402 / 1048576 = 23562.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbeY E75ssbeY). Qed.
Lemma M75ssbeY : 24707493402 mod 1048576 = 945690.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbeY E75ssbeY). Qed.
Lemma E75ssbe : 945690 + 2 = 945692.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssbe : 24707493404 = S (S 24707493402).
Proof.
  rewrite <- (ADD2S 24707493402).
  rewrite (Nat.div_mod_eq 24707493404 1048576) at 1.
  rewrite D75ssbeX, M75ssbeX.
  rewrite (Nat.div_mod_eq 24707493402 1048576).
  rewrite D75ssbeY, M75ssbeY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssbe).
  reflexivity.
Qed.
Lemma REP75be : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 24707493402 ++ w
  = (1, 1) :: repeat (1, 2) 24707493404 ++ w.
Proof. intro w. rewrite NUM75ssbe. reflexivity. Qed.
Lemma NUM75tbe1 : 14523750025 = S (S (S 14523750022)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbe2 : 1512810897 = S 1512810896.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbe3 : 14523750023 = S 14523750022.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbfX : 1512810897 = 1048576 * 1442 + 764305.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbfX : 764305 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbfX : 1512810897 / 1048576 = 1442.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbfX E75ssbfX). Qed.
Lemma M75ssbfX : 1512810897 mod 1048576 = 764305.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbfX E75ssbfX). Qed.
Lemma E75ssbfY : 1512810895 = 1048576 * 1442 + 764303.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbfY : 764303 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbfY : 1512810895 / 1048576 = 1442.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbfY E75ssbfY). Qed.
Lemma M75ssbfY : 1512810895 mod 1048576 = 764303.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbfY E75ssbfY). Qed.
Lemma E75ssbf : 764303 + 2 = 764305.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssbf : 1512810897 = S (S 1512810895).
Proof.
  rewrite <- (ADD2S 1512810895).
  rewrite (Nat.div_mod_eq 1512810897 1048576) at 1.
  rewrite D75ssbfX, M75ssbfX.
  rewrite (Nat.div_mod_eq 1512810895 1048576).
  rewrite D75ssbfY, M75ssbfY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssbf).
  reflexivity.
Qed.
Lemma REP75bf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1512810895 ++ w
  = (1, 1) :: repeat (1, 2) 1512810897 ++ w.
Proof. intro w. rewrite NUM75ssbf. reflexivity. Qed.
Lemma NUM75tbf1 : 620152249 = S (S (S 620152246)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbf2 : 333383108 = S 333383107.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbf3 : 620152247 = S 620152246.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbgX : 3645774046 = 1048576 * 3476 + 923870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbgX : 923870 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbgX : 3645774046 / 1048576 = 3476.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbgX E75ssbgX). Qed.
Lemma M75ssbgX : 3645774046 mod 1048576 = 923870.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbgX E75ssbgX). Qed.
Lemma E75ssbgY : 3645774044 = 1048576 * 3476 + 923868.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbgY : 923868 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbgY : 3645774044 / 1048576 = 3476.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbgY E75ssbgY). Qed.
Lemma M75ssbgY : 3645774044 mod 1048576 = 923868.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbgY E75ssbgY). Qed.
Lemma E75ssbg : 923868 + 2 = 923870.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssbg : 3645774046 = S (S 3645774044).
Proof.
  rewrite <- (ADD2S 3645774044).
  rewrite (Nat.div_mod_eq 3645774046 1048576) at 1.
  rewrite D75ssbgX, M75ssbgX.
  rewrite (Nat.div_mod_eq 3645774044 1048576).
  rewrite D75ssbgY, M75ssbgY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssbg).
  reflexivity.
Qed.
Lemma REP75bg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3645774044 ++ w
  = (1, 1) :: repeat (1, 2) 3645774046 ++ w.
Proof. intro w. rewrite NUM75ssbg. reflexivity. Qed.
Lemma NUM75tbg1 : 1846194005 = S (S (S 1846194002)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbg2 : 33651804 = S 33651803.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbg3 : 1846194003 = S 1846194002.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbh : 33651804 = S (S 33651802).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 33651802 ++ w
  = (1, 1) :: repeat (1, 2) 33651804 ++ w.
Proof. intro w. rewrite NUM75ssbh. reflexivity. Qed.
Lemma NUM75tbh1 : 5380345 = S (S (S 5380342)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbh2 : 626657 = S 626656.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbh3 : 5380343 = S 5380342.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbi : 626657 = S (S 626655).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 626655 ++ w
  = (1, 1) :: repeat (1, 2) 626657 ++ w.
Proof. intro w. rewrite NUM75ssbi. reflexivity. Qed.
Lemma NUM75tbi1 : 108436 = S (S (S 108433)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbi2 : 19621 = S 19620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbi3 : 108434 = S 108433.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbj : 1253318 = S (S 1253316).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1253316 ++ w
  = (1, 1) :: repeat (1, 2) 1253318 ++ w.
Proof. intro w. rewrite NUM75ssbj. reflexivity. Qed.
Lemma NUM75tbj1 : 695848 = S (S (S 695845)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbj2 : 39245 = S 39244.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbj3 : 695846 = S 695845.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbkX : 68924002 = 1048576 * 65 + 766562.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbkX : 766562 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbkX : 68924002 / 1048576 = 65.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbkX E75ssbkX). Qed.
Lemma M75ssbkX : 68924002 mod 1048576 = 766562.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbkX E75ssbkX). Qed.
Lemma E75ssbkY : 68924000 = 1048576 * 65 + 766560.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbkY : 766560 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbkY : 68924000 / 1048576 = 65.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbkY E75ssbkY). Qed.
Lemma M75ssbkY : 68924000 mod 1048576 = 766560.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbkY E75ssbkY). Qed.
Lemma E75ssbk : 766560 + 2 = 766562.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssbk : 68924002 = S (S 68924000).
Proof.
  rewrite <- (ADD2S 68924000).
  rewrite (Nat.div_mod_eq 68924002 1048576) at 1.
  rewrite D75ssbkX, M75ssbkX.
  rewrite (Nat.div_mod_eq 68924000 1048576).
  rewrite D75ssbkY, M75ssbkY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssbk).
  reflexivity.
Qed.
Lemma REP75bk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 68924000 ++ w
  = (1, 1) :: repeat (1, 2) 68924002 ++ w.
Proof. intro w. rewrite NUM75ssbk. reflexivity. Qed.
Lemma NUM75tbk1 : 36158444 = S (S (S 36158441)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbk2 : 1399697 = S 1399696.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbk3 : 36158442 = S 36158441.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbl : 1399697 = S (S 1399695).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1399695 ++ w
  = (1, 1) :: repeat (1, 2) 1399697 ++ w.
Proof. intro w. rewrite NUM75ssbl. reflexivity. Qed.
Lemma NUM75tbl1 : 377811 = S (S (S 377808)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbl2 : 200654 = S 200653.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbl3 : 377809 = S 377808.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbm : 3177208 = S (S 3177206).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3177206 ++ w
  = (1, 1) :: repeat (1, 2) 3177208 ++ w.
Proof. intro w. rewrite NUM75ssbm. reflexivity. Qed.
Lemma NUM75tbm1 : 1600351 = S (S (S 1600348)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbm2 : 27364 = S 27363.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbm3 : 1600349 = S 1600348.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbn : 276916 = S (S 276914).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 276914 ++ w
  = (1, 1) :: repeat (1, 2) 276916 ++ w.
Proof. intro w. rewrite NUM75ssbn. reflexivity. Qed.
Lemma NUM75tbn1 : 171567 = S (S (S 171564)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbn2 : 29739 = S 29738.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbn3 : 171565 = S 171564.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbo : 6942182 = S (S 6942180).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bo : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6942180 ++ w
  = (1, 1) :: repeat (1, 2) 6942182 ++ w.
Proof. intro w. rewrite NUM75ssbo. reflexivity. Qed.
Lemma NUM75tbo1 : 3843130 = S (S (S 3843127)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbo2 : 346708 = S 346707.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbo3 : 3843128 = S 3843127.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbp : 346708 = S (S 346706).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 346706 ++ w
  = (1, 1) :: repeat (1, 2) 346708 ++ w.
Proof. intro w. rewrite NUM75ssbp. reflexivity. Qed.
Lemma NUM75tbp1 : 37023 = S (S (S 37020)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbp2 : 4469 = S 4468.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbp3 : 37021 = S 37020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbq : 702712 = S (S 702710).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 702710 ++ w
  = (1, 1) :: repeat (1, 2) 702712 ++ w.
Proof. intro w. rewrite NUM75ssbq. reflexivity. Qed.
Lemma NUM75tbq1 : 366430 = S (S (S 366427)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbq2 : 11498 = S 11497.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbq3 : 366428 = S 366427.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbrX : 137848008 = 1048576 * 131 + 484552.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbrX : 484552 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbrX : 137848008 / 1048576 = 131.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbrX E75ssbrX). Qed.
Lemma M75ssbrX : 137848008 mod 1048576 = 484552.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbrX E75ssbrX). Qed.
Lemma E75ssbrY : 137848006 = 1048576 * 131 + 484550.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbrY : 484550 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbrY : 137848006 / 1048576 = 131.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbrY E75ssbrY). Qed.
Lemma M75ssbrY : 137848006 mod 1048576 = 484550.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbrY E75ssbrY). Qed.
Lemma E75ssbr : 484550 + 2 = 484552.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssbr : 137848008 = S (S 137848006).
Proof.
  rewrite <- (ADD2S 137848006).
  rewrite (Nat.div_mod_eq 137848008 1048576) at 1.
  rewrite D75ssbrX, M75ssbrX.
  rewrite (Nat.div_mod_eq 137848006 1048576).
  rewrite D75ssbrY, M75ssbrY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssbr).
  reflexivity.
Qed.
Lemma REP75br : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 137848006 ++ w
  = (1, 1) :: repeat (1, 2) 137848008 ++ w.
Proof. intro w. rewrite NUM75ssbr. reflexivity. Qed.
Lemma NUM75tbr1 : 82044265 = S (S (S 82044262)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbr2 : 13884367 = S 13884366.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbr3 : 82044263 = S 82044262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbs : 13884367 = S (S 13884365).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13884365 ++ w
  = (1, 1) :: repeat (1, 2) 13884367 ++ w.
Proof. intro w. rewrite NUM75ssbs. reflexivity. Qed.
Lemma NUM75tbs1 : 8686467 = S (S (S 8686464)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbs2 : 1405427 = S 1405426.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbs3 : 8686465 = S 8686464.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbt : 1405427 = S (S 1405425).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bt : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1405425 ++ w
  = (1, 1) :: repeat (1, 2) 1405427 ++ w.
Proof. intro w. rewrite NUM75ssbt. reflexivity. Qed.
Lemma NUM75tbt1 : 907495 = S (S (S 907492)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbt2 : 109013 = S 109012.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbt3 : 907493 = S 907492.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbu : 218030 = S (S 218028).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 218028 ++ w
  = (1, 1) :: repeat (1, 2) 218030 ++ w.
Proof. intro w. rewrite NUM75ssbu. reflexivity. Qed.
Lemma NUM75tbu1 : 119054 = S (S (S 119051)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbu2 : 31919 = S 31918.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbu3 : 119052 = S 119051.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssbvX : 329971548 = 1048576 * 314 + 718684.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbvX : 718684 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbvX : 329971548 / 1048576 = 314.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbvX E75ssbvX). Qed.
Lemma M75ssbvX : 329971548 mod 1048576 = 718684.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbvX E75ssbvX). Qed.
Lemma E75ssbvY : 329971546 = 1048576 * 314 + 718682.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssbvY : 718682 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssbvY : 329971546 / 1048576 = 314.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssbvY E75ssbvY). Qed.
Lemma M75ssbvY : 329971546 mod 1048576 = 718682.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssbvY E75ssbvY). Qed.
Lemma E75ssbv : 718682 + 2 = 718684.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssbv : 329971548 = S (S 329971546).
Proof.
  rewrite <- (ADD2S 329971546).
  rewrite (Nat.div_mod_eq 329971548 1048576) at 1.
  rewrite D75ssbvX, M75ssbvX.
  rewrite (Nat.div_mod_eq 329971546 1048576).
  rewrite D75ssbvY, M75ssbvY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssbv).
  reflexivity.
Qed.
Lemma REP75bv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 329971546 ++ w
  = (1, 1) :: repeat (1, 2) 329971548 ++ w.
Proof. intro w. rewrite NUM75ssbv. reflexivity. Qed.
Lemma NUM75tbv1 : 171492356 = S (S (S 171492353)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbv2 : 16948629 = S 16948628.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbv3 : 171492354 = S 171492353.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbw : 16948629 = S (S 16948627).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 16948627 ++ w
  = (1, 1) :: repeat (1, 2) 16948629 ++ w.
Proof. intro w. rewrite NUM75ssbw. reflexivity. Qed.
Lemma NUM75tbw1 : 1841491 = S (S (S 1841488)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbw2 : 273243 = S 273242.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbw3 : 1841489 = S 1841488.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbx : 273243 = S (S 273241).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 273241 ++ w
  = (1, 1) :: repeat (1, 2) 273243 ++ w.
Proof. intro w. rewrite NUM75ssbx. reflexivity. Qed.
Lemma NUM75tbx1 : 75985 = S (S (S 75982)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbx2 : 39243 = S 39242.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbx3 : 75983 = S 75982.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssby : 622474 = S (S 622472).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75by : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 622472 ++ w
  = (1, 1) :: repeat (1, 2) 622474 ++ w.
Proof. intro w. rewrite NUM75ssby. reflexivity. Qed.
Lemma NUM75tby1 : 312486 = S (S (S 312483)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tby2 : 4049 = S 4048.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tby3 : 312484 = S 312483.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssbz : 33947314 = S (S 33947312).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75bz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 33947312 ++ w
  = (1, 1) :: repeat (1, 2) 33947314 ++ w.
Proof. intro w. rewrite NUM75ssbz. reflexivity. Qed.
Lemma NUM75tbz1 : 18193581 = S (S (S 18193578)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbz2 : 658379 = S 658378.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tbz3 : 18193579 = S 18193578.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssca : 658379 = S (S 658377).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ca : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 658377 ++ w
  = (1, 1) :: repeat (1, 2) 658379 ++ w.
Proof. intro w. rewrite NUM75ssca. reflexivity. Qed.
Lemma NUM75tca1 : 150175 = S (S (S 150172)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tca2 : 78035 = S 78034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tca3 : 150173 = S 150172.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscb : 1466936 = S (S 1466934).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1466934 ++ w
  = (1, 1) :: repeat (1, 2) 1466936 ++ w.
Proof. intro w. rewrite NUM75sscb. reflexivity. Qed.
Lemma NUM75tcb1 : 736414 = S (S (S 736411)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcb2 : 30027 = S 30026.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcb3 : 736412 = S 736411.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscc : 2933876 = S (S 2933874).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2933874 ++ w
  = (1, 1) :: repeat (1, 2) 2933876 ++ w.
Proof. intro w. rewrite NUM75sscc. reflexivity. Qed.
Lemma NUM75tcc1 : 1727817 = S (S (S 1727814)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcc2 : 278939 = S 278938.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcc3 : 1727815 = S 1727814.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscd : 278939 = S (S 278937).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 278937 ++ w
  = (1, 1) :: repeat (1, 2) 278939 ++ w.
Proof. intro w. rewrite NUM75sscd. reflexivity. Qed.
Lemma NUM75tcd1 : 150185 = S (S (S 150182)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcd2 : 56615 = S 56614.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcd3 : 150183 = S 150182.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssceX : 53621566946 = 1048576 * 51137 + 536034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssceX : 536034 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssceX : 53621566946 / 1048576 = 51137.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssceX E75ssceX). Qed.
Lemma M75ssceX : 53621566946 mod 1048576 = 536034.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssceX E75ssceX). Qed.
Lemma E75ssceY : 53621566944 = 1048576 * 51137 + 536032.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssceY : 536032 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssceY : 53621566944 / 1048576 = 51137.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssceY E75ssceY). Qed.
Lemma M75ssceY : 53621566944 mod 1048576 = 536032.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssceY E75ssceY). Qed.
Lemma E75ssce : 536032 + 2 = 536034.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssce : 53621566946 = S (S 53621566944).
Proof.
  rewrite <- (ADD2S 53621566944).
  rewrite (Nat.div_mod_eq 53621566946 1048576) at 1.
  rewrite D75ssceX, M75ssceX.
  rewrite (Nat.div_mod_eq 53621566944 1048576).
  rewrite D75ssceY, M75ssceY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssce).
  reflexivity.
Qed.
Lemma REP75ce : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 53621566944 ++ w
  = (1, 1) :: repeat (1, 2) 53621566946 ++ w.
Proof. intro w. rewrite NUM75ssce. reflexivity. Qed.
Lemma NUM75tce1 : 32704444772 = S (S (S 32704444769)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tce2 : 4305717146 = S 4305717145.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tce3 : 32704444770 = S 32704444769.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sscfX : 4305717146 = 1048576 * 4106 + 264090.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscfX : 264090 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscfX : 4305717146 / 1048576 = 4106.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscfX E75sscfX). Qed.
Lemma M75sscfX : 4305717146 mod 1048576 = 264090.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscfX E75sscfX). Qed.
Lemma E75sscfY : 4305717144 = 1048576 * 4106 + 264088.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscfY : 264088 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscfY : 4305717144 / 1048576 = 4106.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscfY E75sscfY). Qed.
Lemma M75sscfY : 4305717144 mod 1048576 = 264088.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscfY E75sscfY). Qed.
Lemma E75sscf : 264088 + 2 = 264090.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75sscf : 4305717146 = S (S 4305717144).
Proof.
  rewrite <- (ADD2S 4305717144).
  rewrite (Nat.div_mod_eq 4305717146 1048576) at 1.
  rewrite D75sscfX, M75sscfX.
  rewrite (Nat.div_mod_eq 4305717144 1048576).
  rewrite D75sscfY, M75sscfY.
  rewrite <- Nat.add_assoc.
  rewrite (E75sscf).
  reflexivity.
Qed.
Lemma REP75cf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4305717144 ++ w
  = (1, 1) :: repeat (1, 2) 4305717146 ++ w.
Proof. intro w. rewrite NUM75sscf. reflexivity. Qed.
Lemma NUM75tcf1 : 399672013 = S (S (S 399672010)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcf2 : 75969823 = S 75969822.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcf3 : 399672011 = S 399672010.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sscgX : 75969823 = 1048576 * 72 + 472351.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscgX : 472351 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscgX : 75969823 / 1048576 = 72.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscgX E75sscgX). Qed.
Lemma M75sscgX : 75969823 mod 1048576 = 472351.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscgX E75sscgX). Qed.
Lemma E75sscgY : 75969821 = 1048576 * 72 + 472349.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscgY : 472349 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscgY : 75969821 / 1048576 = 72.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscgY E75sscgY). Qed.
Lemma M75sscgY : 75969821 mod 1048576 = 472349.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscgY E75sscgY). Qed.
Lemma E75sscg : 472349 + 2 = 472351.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75sscg : 75969823 = S (S 75969821).
Proof.
  rewrite <- (ADD2S 75969821).
  rewrite (Nat.div_mod_eq 75969823 1048576) at 1.
  rewrite D75sscgX, M75sscgX.
  rewrite (Nat.div_mod_eq 75969821 1048576).
  rewrite D75sscgY, M75sscgY.
  rewrite <- Nat.add_assoc.
  rewrite (E75sscg).
  reflexivity.
Qed.
Lemma REP75cg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 75969821 ++ w
  = (1, 1) :: repeat (1, 2) 75969823 ++ w.
Proof. intro w. rewrite NUM75sscg. reflexivity. Qed.
Lemma NUM75tcg1 : 40985006 = S (S (S 40985003)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcg2 : 3528710 = S 3528709.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcg3 : 40985004 = S 40985003.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssch : 3528710 = S (S 3528708).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ch : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3528708 ++ w
  = (1, 1) :: repeat (1, 2) 3528710 ++ w.
Proof. intro w. rewrite NUM75ssch. reflexivity. Qed.
Lemma NUM75tch1 : 411697 = S (S (S 411694)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tch2 : 69109 = S 69108.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tch3 : 411695 = S 411694.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssci : 7330900 = S (S 7330898).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ci : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7330898 ++ w
  = (1, 1) :: repeat (1, 2) 7330900 ++ w.
Proof. intro w. rewrite NUM75ssci. reflexivity. Qed.
Lemma NUM75tci1 : 3666932 = S (S (S 3666929)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tci2 : 69942 = S 69941.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tci3 : 3666930 = S 3666929.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscj : 296322 = S (S 296320).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 296320 ++ w
  = (1, 1) :: repeat (1, 2) 296322 ++ w.
Proof. intro w. rewrite NUM75sscj. reflexivity. Qed.
Lemma NUM75tcj1 : 180924 = S (S (S 180921)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcj2 : 26189 = S 26188.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcj3 : 180922 = S 180921.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssck : 592648 = S (S 592646).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ck : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 592646 ++ w
  = (1, 1) :: repeat (1, 2) 592648 ++ w.
Proof. intro w. rewrite NUM75ssck. reflexivity. Qed.
Lemma NUM75tck1 : 309163 = S (S (S 309160)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tck2 : 115703 = S 115702.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tck3 : 309161 = S 309160.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssclX : 8859166660 = 1048576 * 8448 + 796612.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssclX : 796612 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssclX : 8859166660 / 1048576 = 8448.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssclX E75ssclX). Qed.
Lemma M75ssclX : 8859166660 mod 1048576 = 796612.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssclX E75ssclX). Qed.
Lemma E75ssclY : 8859166658 = 1048576 * 8448 + 796610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssclY : 796610 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssclY : 8859166658 / 1048576 = 8448.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssclY E75ssclY). Qed.
Lemma M75ssclY : 8859166658 mod 1048576 = 796610.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssclY E75ssclY). Qed.
Lemma E75sscl : 796610 + 2 = 796612.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75sscl : 8859166660 = S (S 8859166658).
Proof.
  rewrite <- (ADD2S 8859166658).
  rewrite (Nat.div_mod_eq 8859166660 1048576) at 1.
  rewrite D75ssclX, M75ssclX.
  rewrite (Nat.div_mod_eq 8859166658 1048576).
  rewrite D75ssclY, M75ssclY.
  rewrite <- Nat.add_assoc.
  rewrite (E75sscl).
  reflexivity.
Qed.
Lemma REP75cl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8859166658 ++ w
  = (1, 1) :: repeat (1, 2) 8859166660 ++ w.
Proof. intro w. rewrite NUM75sscl. reflexivity. Qed.
Lemma NUM75tcl1 : 4457656796 = S (S (S 4457656793)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcl2 : 95235604 = S 95235603.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcl3 : 4457656794 = S 4457656793.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sscmX : 95235604 = 1048576 * 90 + 863764.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscmX : 863764 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscmX : 95235604 / 1048576 = 90.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscmX E75sscmX). Qed.
Lemma M75sscmX : 95235604 mod 1048576 = 863764.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscmX E75sscmX). Qed.
Lemma E75sscmY : 95235602 = 1048576 * 90 + 863762.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscmY : 863762 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscmY : 95235602 / 1048576 = 90.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscmY E75sscmY). Qed.
Lemma M75sscmY : 95235602 mod 1048576 = 863762.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscmY E75sscmY). Qed.
Lemma E75sscm : 863762 + 2 = 863764.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75sscm : 95235604 = S (S 95235602).
Proof.
  rewrite <- (ADD2S 95235602).
  rewrite (Nat.div_mod_eq 95235604 1048576) at 1.
  rewrite D75sscmX, M75sscmX.
  rewrite (Nat.div_mod_eq 95235602 1048576).
  rewrite D75sscmY, M75sscmY.
  rewrite <- Nat.add_assoc.
  rewrite (E75sscm).
  reflexivity.
Qed.
Lemma REP75cm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 95235602 ++ w
  = (1, 1) :: repeat (1, 2) 95235604 ++ w.
Proof. intro w. rewrite NUM75sscm. reflexivity. Qed.
Lemma NUM75tcm1 : 14661803 = S (S (S 14661800)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcm2 : 8788423 = S 8788422.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcm3 : 14661801 = S 14661800.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75sscnX : 205133014 = 1048576 * 195 + 660694.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscnX : 660694 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscnX : 205133014 / 1048576 = 195.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscnX E75sscnX). Qed.
Lemma M75sscnX : 205133014 mod 1048576 = 660694.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscnX E75sscnX). Qed.
Lemma E75sscnY : 205133012 = 1048576 * 195 + 660692.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75sscnY : 660692 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75sscnY : 205133012 / 1048576 = 195.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75sscnY E75sscnY). Qed.
Lemma M75sscnY : 205133012 mod 1048576 = 660692.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75sscnY E75sscnY). Qed.
Lemma E75sscn : 660692 + 2 = 660694.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75sscn : 205133014 = S (S 205133012).
Proof.
  rewrite <- (ADD2S 205133012).
  rewrite (Nat.div_mod_eq 205133014 1048576) at 1.
  rewrite D75sscnX, M75sscnX.
  rewrite (Nat.div_mod_eq 205133012 1048576).
  rewrite D75sscnY, M75sscnY.
  rewrite <- Nat.add_assoc.
  rewrite (E75sscn).
  reflexivity.
Qed.
Lemma REP75cn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 205133012 ++ w
  = (1, 1) :: repeat (1, 2) 205133014 ++ w.
Proof. intro w. rewrite NUM75sscn. reflexivity. Qed.
Lemma NUM75tcn1 : 104024027 = S (S (S 104024024)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcn2 : 1263053 = S 1263052.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcn3 : 104024025 = S 104024024.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssco : 1263053 = S (S 1263051).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75co : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1263051 ++ w
  = (1, 1) :: repeat (1, 2) 1263053 ++ w.
Proof. intro w. rewrite NUM75ssco. reflexivity. Qed.
Lemma NUM75tco1 : 836758 = S (S (S 836755)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tco2 : 154631 = S 154630.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tco3 : 836756 = S 836755.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscp : 2526110 = S (S 2526108).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2526108 ++ w
  = (1, 1) :: repeat (1, 2) 2526110 ++ w.
Proof. intro w. rewrite NUM75sscp. reflexivity. Qed.
Lemma NUM75tcp1 : 1790546 = S (S (S 1790543)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcp2 : 320803 = S 320802.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcp3 : 1790544 = S 1790543.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscq : 320803 = S (S 320801).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 320801 ++ w
  = (1, 1) :: repeat (1, 2) 320803 ++ w.
Proof. intro w. rewrite NUM75sscq. reflexivity. Qed.
Lemma NUM75tcq1 : 167037 = S (S (S 167034)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcq2 : 7858 = S 7857.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcq3 : 167035 = S 167034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscr : 5052224 = S (S 5052222).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5052222 ++ w
  = (1, 1) :: repeat (1, 2) 5052224 ++ w.
Proof. intro w. rewrite NUM75sscr. reflexivity. Qed.
Lemma NUM75tcr1 : 3675047 = S (S (S 3675044)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcr2 : 687531 = S 687530.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcr3 : 3675045 = S 3675044.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscs : 687531 = S (S 687529).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cs : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 687529 ++ w
  = (1, 1) :: repeat (1, 2) 687531 ++ w.
Proof. intro w. rewrite NUM75sscs. reflexivity. Qed.
Lemma NUM75tcs1 : 402325 = S (S (S 402322)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcs2 : 45214 = S 45213.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcs3 : 402323 = S 402322.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssct : 12404434 = S (S 12404432).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ct : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 12404432 ++ w
  = (1, 1) :: repeat (1, 2) 12404434 ++ w.
Proof. intro w. rewrite NUM75ssct. reflexivity. Qed.
Lemma NUM75tct1 : 6554398 = S (S (S 6554395)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tct2 : 872319 = S 872318.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tct3 : 6554396 = S 6554395.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscu : 872319 = S (S 872317).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cu : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 872317 ++ w
  = (1, 1) :: repeat (1, 2) 872319 ++ w.
Proof. intro w. rewrite NUM75sscu. reflexivity. Qed.
Lemma NUM75tcu1 : 95997 = S (S (S 95994)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcu2 : 25981 = S 25980.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcu3 : 95995 = S 95994.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscv : 1788674 = S (S 1788672).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cv : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1788672 ++ w
  = (1, 1) :: repeat (1, 2) 1788674 ++ w.
Proof. intro w. rewrite NUM75sscv. reflexivity. Qed.
Lemma NUM75tcv1 : 924285 = S (S (S 924282)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcv2 : 26570 = S 26569.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcv3 : 924283 = S 924282.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscw : 24808872 = S (S 24808870).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 24808870 ++ w
  = (1, 1) :: repeat (1, 2) 24808872 ++ w.
Proof. intro w. rewrite NUM75sscw. reflexivity. Qed.
Lemma NUM75tcw1 : 13636841 = S (S (S 13636838)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcw2 : 4030241 = S 4030240.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcw3 : 13636839 = S 13636838.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscx : 4030241 = S (S 4030239).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cx : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4030239 ++ w
  = (1, 1) :: repeat (1, 2) 4030241 ++ w.
Proof. intro w. rewrite NUM75sscx. reflexivity. Qed.
Lemma NUM75tcx1 : 2079074 = S (S (S 2079071)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcx2 : 181415 = S 181414.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcx3 : 2079072 = S 2079071.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscy : 181415 = S (S 181413).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cy : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 181413 ++ w
  = (1, 1) :: repeat (1, 2) 181415 ++ w.
Proof. intro w. rewrite NUM75sscy. reflexivity. Qed.
Lemma NUM75tcy1 : 25807 = S (S (S 25804)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcy2 : 13127 = S 13126.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcy3 : 25805 = S 25804.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75sscz : 388640 = S (S 388638).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75cz : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 388638 ++ w
  = (1, 1) :: repeat (1, 2) 388640 ++ w.
Proof. intro w. rewrite NUM75sscz. reflexivity. Qed.
Lemma NUM75tcz1 : 194542 = S (S (S 194539)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcz2 : 3711 = S 3710.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tcz3 : 194540 = S 194539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssdaX : 422180662 = 1048576 * 402 + 653110.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdaX : 653110 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdaX : 422180662 / 1048576 = 402.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdaX E75ssdaX). Qed.
Lemma M75ssdaX : 422180662 mod 1048576 = 653110.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdaX E75ssdaX). Qed.
Lemma E75ssdaY : 422180660 = 1048576 * 402 + 653108.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdaY : 653108 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdaY : 422180660 / 1048576 = 402.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdaY E75ssdaY). Qed.
Lemma M75ssdaY : 422180660 mod 1048576 = 653108.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdaY E75ssdaY). Qed.
Lemma E75ssda : 653108 + 2 = 653110.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssda : 422180662 = S (S 422180660).
Proof.
  rewrite <- (ADD2S 422180660).
  rewrite (Nat.div_mod_eq 422180662 1048576) at 1.
  rewrite D75ssdaX, M75ssdaX.
  rewrite (Nat.div_mod_eq 422180660 1048576).
  rewrite D75ssdaY, M75ssdaY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssda).
  reflexivity.
Qed.
Lemma REP75da : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 422180660 ++ w
  = (1, 1) :: repeat (1, 2) 422180662 ++ w.
Proof. intro w. rewrite NUM75ssda. reflexivity. Qed.
Lemma NUM75tda1 : 260327118 = S (S (S 260327115)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tda2 : 32869358 = S 32869357.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tda3 : 260327116 = S 260327115.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdb : 32869358 = S (S 32869356).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75db : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 32869356 ++ w
  = (1, 1) :: repeat (1, 2) 32869358 ++ w.
Proof. intro w. rewrite NUM75ssdb. reflexivity. Qed.
Lemma NUM75tdb1 : 4969200 = S (S (S 4969197)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdb2 : 777283 = S 777282.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdb3 : 4969198 = S 4969197.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdc : 777283 = S (S 777281).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 777281 ++ w
  = (1, 1) :: repeat (1, 2) 777283 ++ w.
Proof. intro w. rewrite NUM75ssdc. reflexivity. Qed.
Lemma NUM75tdc1 : 466035 = S (S (S 466032)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdc2 : 65155 = S 65154.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdc3 : 466033 = S 466032.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdd : 1569970 = S (S 1569968).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1569968 ++ w
  = (1, 1) :: repeat (1, 2) 1569970 ++ w.
Proof. intro w. rewrite NUM75ssdd. reflexivity. Qed.
Lemma NUM75tdd1 : 1119863 = S (S (S 1119860)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdd2 : 200112 = S 200111.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdd3 : 1119861 = S 1119860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssde : 200112 = S (S 200110).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75de : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 200110 ++ w
  = (1, 1) :: repeat (1, 2) 200112 ++ w.
Proof. intro w. rewrite NUM75ssde. reflexivity. Qed.
Lemma NUM75tde1 : 24347 = S (S (S 24344)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tde2 : 4103 = S 4102.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tde3 : 24345 = S 24344.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssdfX : 65738720 = 1048576 * 62 + 727008.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdfX : 727008 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdfX : 65738720 / 1048576 = 62.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdfX E75ssdfX). Qed.
Lemma M75ssdfX : 65738720 mod 1048576 = 727008.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdfX E75ssdfX). Qed.
Lemma E75ssdfY : 65738718 = 1048576 * 62 + 727006.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdfY : 727006 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdfY : 65738718 / 1048576 = 62.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdfY E75ssdfY). Qed.
Lemma M75ssdfY : 65738718 mod 1048576 = 727006.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdfY E75ssdfY). Qed.
Lemma E75ssdf : 727006 + 2 = 727008.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssdf : 65738720 = S (S 65738718).
Proof.
  rewrite <- (ADD2S 65738718).
  rewrite (Nat.div_mod_eq 65738720 1048576) at 1.
  rewrite D75ssdfX, M75ssdfX.
  rewrite (Nat.div_mod_eq 65738718 1048576).
  rewrite D75ssdfY, M75ssdfY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssdf).
  reflexivity.
Qed.
Lemma REP75df : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 65738718 ++ w
  = (1, 1) :: repeat (1, 2) 65738720 ++ w.
Proof. intro w. rewrite NUM75ssdf. reflexivity. Qed.
Lemma NUM75tdf1 : 33144047 = S (S (S 33144044)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdf2 : 3859579 = S 3859578.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdf3 : 33144045 = S 33144044.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdg : 3859579 = S (S 3859577).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3859577 ++ w
  = (1, 1) :: repeat (1, 2) 3859579 ++ w.
Proof. intro w. rewrite NUM75ssdg. reflexivity. Qed.
Lemma NUM75tdg1 : 1986336 = S (S (S 1986333)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdg2 : 208322 = S 208321.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdg3 : 1986334 = S 1986333.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdh : 208322 = S (S 208320).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 208320 ++ w
  = (1, 1) :: repeat (1, 2) 208322 ++ w.
Proof. intro w. rewrite NUM75ssdh. reflexivity. Qed.
Lemma NUM75tdh1 : 4320 = S (S (S 4317)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdh2 : 1583 = S 1582.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdh3 : 4318 = S 4317.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdi : 416648 = S (S 416646).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75di : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 416646 ++ w
  = (1, 1) :: repeat (1, 2) 416648 ++ w.
Proof. intro w. rewrite NUM75ssdi. reflexivity. Qed.
Lemma NUM75tdi1 : 209473 = S (S (S 209470)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdi2 : 3191 = S 3190.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdi3 : 209471 = S 209470.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdj : 7719162 = S (S 7719160).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7719160 ++ w
  = (1, 1) :: repeat (1, 2) 7719162 ++ w.
Proof. intro w. rewrite NUM75ssdj. reflexivity. Qed.
Lemma NUM75tdj1 : 4595970 = S (S (S 4595967)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdj2 : 918157 = S 918156.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdj3 : 4595968 = S 4595967.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdk : 918157 = S (S 918155).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 918155 ++ w
  = (1, 1) :: repeat (1, 2) 918157 ++ w.
Proof. intro w. rewrite NUM75ssdk. reflexivity. Qed.
Lemma NUM75tdk1 : 495890 = S (S (S 495887)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdk2 : 43730 = S 43729.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdk3 : 495888 = S 495887.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssdlX : 844361328 = 1048576 * 805 + 257648.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdlX : 257648 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdlX : 844361328 / 1048576 = 805.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdlX E75ssdlX). Qed.
Lemma M75ssdlX : 844361328 mod 1048576 = 257648.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdlX E75ssdlX). Qed.
Lemma E75ssdlY : 844361326 = 1048576 * 805 + 257646.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdlY : 257646 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdlY : 844361326 / 1048576 = 805.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdlY E75ssdlY). Qed.
Lemma M75ssdlY : 844361326 mod 1048576 = 257646.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdlY E75ssdlY). Qed.
Lemma E75ssdl : 257646 + 2 = 257648.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssdl : 844361328 = S (S 844361326).
Proof.
  rewrite <- (ADD2S 844361326).
  rewrite (Nat.div_mod_eq 844361328 1048576) at 1.
  rewrite D75ssdlX, M75ssdlX.
  rewrite (Nat.div_mod_eq 844361326 1048576).
  rewrite D75ssdlY, M75ssdlY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssdl).
  reflexivity.
Qed.
Lemma REP75dl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 844361326 ++ w
  = (1, 1) :: repeat (1, 2) 844361328 ++ w.
Proof. intro w. rewrite NUM75ssdl. reflexivity. Qed.
Lemma NUM75tdl1 : 485291619 = S (S (S 485291616)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdl2 : 141464003 = S 141464002.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdl3 : 485291617 = S 485291616.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E75ssdmX : 141464003 = 1048576 * 134 + 954819.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdmX : 954819 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdmX : 141464003 / 1048576 = 134.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdmX E75ssdmX). Qed.
Lemma M75ssdmX : 141464003 mod 1048576 = 954819.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdmX E75ssdmX). Qed.
Lemma E75ssdmY : 141464001 = 1048576 * 134 + 954817.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75ssdmY : 954817 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75ssdmY : 141464001 / 1048576 = 134.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75ssdmY E75ssdmY). Qed.
Lemma M75ssdmY : 141464001 mod 1048576 = 954817.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75ssdmY E75ssdmY). Qed.
Lemma E75ssdm : 954817 + 2 = 954819.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM75ssdm : 141464003 = S (S 141464001).
Proof.
  rewrite <- (ADD2S 141464001).
  rewrite (Nat.div_mod_eq 141464003 1048576) at 1.
  rewrite D75ssdmX, M75ssdmX.
  rewrite (Nat.div_mod_eq 141464001 1048576).
  rewrite D75ssdmY, M75ssdmY.
  rewrite <- Nat.add_assoc.
  rewrite (E75ssdm).
  reflexivity.
Qed.
Lemma REP75dm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 141464001 ++ w
  = (1, 1) :: repeat (1, 2) 141464003 ++ w.
Proof. intro w. rewrite NUM75ssdm. reflexivity. Qed.
Lemma NUM75tdm1 : 81177048 = S (S (S 81177045)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdm2 : 10478815 = S 10478814.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdm3 : 81177046 = S 81177045.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdn : 10478815 = S (S 10478813).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10478813 ++ w
  = (1, 1) :: repeat (1, 2) 10478815 ++ w.
Proof. intro w. rewrite NUM75ssdn. reflexivity. Qed.
Lemma NUM75tdn1 : 1836317 = S (S (S 1836314)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdn2 : 1151654 = S 1151653.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdn3 : 1836315 = S 1836314.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdo : 22793950 = S (S 22793948).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75do : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 22793948 ++ w
  = (1, 1) :: repeat (1, 2) 22793950 ++ w.
Proof. intro w. rewrite NUM75ssdo. reflexivity. Qed.
Lemma NUM75tdo1 : 11630469 = S (S (S 11630466)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdo2 : 188517 = S 188516.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdo3 : 11630467 = S 11630466.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdp : 188517 = S (S 188515).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 188515 ++ w
  = (1, 1) :: repeat (1, 2) 188517 ++ w.
Proof. intro w. rewrite NUM75ssdp. reflexivity. Qed.
Lemma NUM75tdp1 : 107716 = S (S (S 107713)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdp2 : 13662 = S 13661.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdp3 : 107714 = S 107713.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdq : 377038 = S (S 377036).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 377036 ++ w
  = (1, 1) :: repeat (1, 2) 377038 ++ w.
Proof. intro w. rewrite NUM75ssdq. reflexivity. Qed.
Lemma NUM75tdq1 : 214248 = S (S (S 214245)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdq2 : 60351 = S 60350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdq3 : 214246 = S 214245.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdr : 754080 = S (S 754078).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dr : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 754078 ++ w
  = (1, 1) :: repeat (1, 2) 754080 ++ w.
Proof. intro w. rewrite NUM75ssdr. reflexivity. Qed.
Lemma NUM75tdr1 : 470581 = S (S (S 470578)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdr2 : 120705 = S 120704.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdr3 : 470579 = S 470578.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssds : 1737332 = S (S 1737330).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75ds : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1737330 ++ w
  = (1, 1) :: repeat (1, 2) 1737332 ++ w.
Proof. intro w. rewrite NUM75ssds. reflexivity. Qed.
Lemma NUM75tds1 : 995494 = S (S (S 995491)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tds2 : 145780 = S 145779.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tds3 : 995492 = S 995491.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75ssdt : 332880 = S (S 332878).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP75dt : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 332878 ++ w
  = (1, 1) :: repeat (1, 2) 332880 ++ w.
Proof. intro w. rewrite NUM75ssdt. reflexivity. Qed.
Lemma NUM75tdt1 : 169876 = S (S (S 169873)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdt2 : 5259 = S 5258.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM75tdt3 : 169874 = S 169873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
