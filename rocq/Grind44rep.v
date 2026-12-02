Require Import List Arith Lia.
Require Import Grind44h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE76 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen76.py).   *)
Lemma E76ssaX : 8516349784692 = 1048576 * 8121824 + 62068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssaX : 62068 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssaX : 8516349784692 / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssaX E76ssaX). Qed.
Lemma M76ssaX : 8516349784692 mod 1048576 = 62068.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssaX E76ssaX). Qed.
Lemma E76ssaY : 8516349784690 = 1048576 * 8121824 + 62066.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssaY : 62066 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssaY : 8516349784690 / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssaY E76ssaY). Qed.
Lemma M76ssaY : 8516349784690 mod 1048576 = 62066.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssaY E76ssaY). Qed.
Lemma E76ssa : 62066 + 2 = 62068.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssa : 8516349784692 = S (S 8516349784690).
Proof.
  rewrite <- (ADD2S 8516349784690).
  rewrite (Nat.div_mod_eq 8516349784692 1048576) at 1.
  rewrite D76ssaX, M76ssaX.
  rewrite (Nat.div_mod_eq 8516349784690 1048576).
  rewrite D76ssaY, M76ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssa).
  reflexivity.
Qed.
Lemma REP76a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8516349784690 ++ w
  = (1, 1) :: repeat (1, 2) 8516349784692 ++ w.
Proof. intro w. rewrite NUM76ssa. reflexivity. Qed.
Lemma NUM76ta1 : 4577375063547 = S (S (S 4577375063544)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ta2 : 1461530728775 = S 1461530728774.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ta3 : 4577375063545 = S 4577375063544.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssbX : 1461530728775 = 1048576 * 1393824 + 334151.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssbX : 334151 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssbX : 1461530728775 / 1048576 = 1393824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssbX E76ssbX). Qed.
Lemma M76ssbX : 1461530728775 mod 1048576 = 334151.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssbX E76ssbX). Qed.
Lemma E76ssbY : 1461530728773 = 1048576 * 1393824 + 334149.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssbY : 334149 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssbY : 1461530728773 / 1048576 = 1393824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssbY E76ssbY). Qed.
Lemma M76ssbY : 1461530728773 mod 1048576 = 334149.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssbY E76ssbY). Qed.
Lemma E76ssb : 334149 + 2 = 334151.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssb : 1461530728775 = S (S 1461530728773).
Proof.
  rewrite <- (ADD2S 1461530728773).
  rewrite (Nat.div_mod_eq 1461530728775 1048576) at 1.
  rewrite D76ssbX, M76ssbX.
  rewrite (Nat.div_mod_eq 1461530728773 1048576).
  rewrite D76ssbY, M76ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssb).
  reflexivity.
Qed.
Lemma REP76b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1461530728773 ++ w
  = (1, 1) :: repeat (1, 2) 1461530728775 ++ w.
Proof. intro w. rewrite NUM76ssb. reflexivity. Qed.
Lemma NUM76tb1 : 937880765119 = S (S (S 937880765116)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tb2 : 107243133895 = S 107243133894.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tb3 : 937880765117 = S 937880765116.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76sscX : 107243133895 = 1048576 * 102275 + 23495.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76sscX : 23495 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76sscX : 107243133895 / 1048576 = 102275.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76sscX E76sscX). Qed.
Lemma M76sscX : 107243133895 mod 1048576 = 23495.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76sscX E76sscX). Qed.
Lemma E76sscY : 107243133893 = 1048576 * 102275 + 23493.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76sscY : 23493 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76sscY : 107243133893 / 1048576 = 102275.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76sscY E76sscY). Qed.
Lemma M76sscY : 107243133893 mod 1048576 = 23493.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76sscY E76sscY). Qed.
Lemma E76ssc : 23493 + 2 = 23495.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssc : 107243133895 = S (S 107243133893).
Proof.
  rewrite <- (ADD2S 107243133893).
  rewrite (Nat.div_mod_eq 107243133895 1048576) at 1.
  rewrite D76sscX, M76sscX.
  rewrite (Nat.div_mod_eq 107243133893 1048576).
  rewrite D76sscY, M76sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssc).
  reflexivity.
Qed.
Lemma REP76c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 107243133893 ++ w
  = (1, 1) :: repeat (1, 2) 107243133895 ++ w.
Proof. intro w. rewrite NUM76ssc. reflexivity. Qed.
Lemma NUM76tc1 : 59996244101 = S (S (S 59996244098)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tc2 : 17718333323 = S 17718333322.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tc3 : 59996244099 = S 59996244098.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssdX : 17718333323 = 1048576 * 16897 + 544651.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssdX : 544651 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssdX : 17718333323 / 1048576 = 16897.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssdX E76ssdX). Qed.
Lemma M76ssdX : 17718333323 mod 1048576 = 544651.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssdX E76ssdX). Qed.
Lemma E76ssdY : 17718333321 = 1048576 * 16897 + 544649.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssdY : 544649 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssdY : 17718333321 / 1048576 = 16897.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssdY E76ssdY). Qed.
Lemma M76ssdY : 17718333321 mod 1048576 = 544649.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssdY E76ssdY). Qed.
Lemma E76ssd : 544649 + 2 = 544651.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssd : 17718333323 = S (S 17718333321).
Proof.
  rewrite <- (ADD2S 17718333321).
  rewrite (Nat.div_mod_eq 17718333323 1048576) at 1.
  rewrite D76ssdX, M76ssdX.
  rewrite (Nat.div_mod_eq 17718333321 1048576).
  rewrite D76ssdY, M76ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssd).
  reflexivity.
Qed.
Lemma REP76d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 17718333321 ++ w
  = (1, 1) :: repeat (1, 2) 17718333323 ++ w.
Proof. intro w. rewrite NUM76ssd. reflexivity. Qed.
Lemma NUM76td1 : 10183002231 = S (S (S 10183002228)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76td2 : 1891086269 = S 1891086268.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76td3 : 10183002229 = S 10183002228.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76sseX : 1891086269 = 1048576 * 1803 + 503741.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76sseX : 503741 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76sseX : 1891086269 / 1048576 = 1803.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76sseX E76sseX). Qed.
Lemma M76sseX : 1891086269 mod 1048576 = 503741.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76sseX E76sseX). Qed.
Lemma E76sseY : 1891086267 = 1048576 * 1803 + 503739.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76sseY : 503739 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76sseY : 1891086267 / 1048576 = 1803.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76sseY E76sseY). Qed.
Lemma M76sseY : 1891086267 mod 1048576 = 503739.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76sseY E76sseY). Qed.
Lemma E76sse : 503739 + 2 = 503741.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76sse : 1891086269 = S (S 1891086267).
Proof.
  rewrite <- (ADD2S 1891086267).
  rewrite (Nat.div_mod_eq 1891086269 1048576) at 1.
  rewrite D76sseX, M76sseX.
  rewrite (Nat.div_mod_eq 1891086267 1048576).
  rewrite D76sseY, M76sseY.
  rewrite <- Nat.add_assoc.
  rewrite (E76sse).
  reflexivity.
Qed.
Lemma REP76e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1891086267 ++ w
  = (1, 1) :: repeat (1, 2) 1891086269 ++ w.
Proof. intro w. rewrite NUM76sse. reflexivity. Qed.
Lemma NUM76te1 : 1127289338 = S (S (S 1127289335)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76te2 : 156095516 = S 156095515.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76te3 : 1127289336 = S 1127289335.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssfX : 156095516 = 1048576 * 148 + 906268.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssfX : 906268 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssfX : 156095516 / 1048576 = 148.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssfX E76ssfX). Qed.
Lemma M76ssfX : 156095516 mod 1048576 = 906268.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssfX E76ssfX). Qed.
Lemma E76ssfY : 156095514 = 1048576 * 148 + 906266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssfY : 906266 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssfY : 156095514 / 1048576 = 148.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssfY E76ssfY). Qed.
Lemma M76ssfY : 156095514 mod 1048576 = 906266.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssfY E76ssfY). Qed.
Lemma E76ssf : 906266 + 2 = 906268.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssf : 156095516 = S (S 156095514).
Proof.
  rewrite <- (ADD2S 156095514).
  rewrite (Nat.div_mod_eq 156095516 1048576) at 1.
  rewrite D76ssfX, M76ssfX.
  rewrite (Nat.div_mod_eq 156095514 1048576).
  rewrite D76ssfY, M76ssfY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssf).
  reflexivity.
Qed.
Lemma REP76f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 156095514 ++ w
  = (1, 1) :: repeat (1, 2) 156095516 ++ w.
Proof. intro w. rewrite NUM76ssf. reflexivity. Qed.
Lemma NUM76tf1 : 51104429 = S (S (S 51104426)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tf2 : 26268618 = S 26268617.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tf3 : 51104427 = S 51104426.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssgX : 363295464 = 1048576 * 346 + 488168.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssgX : 488168 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssgX : 363295464 / 1048576 = 346.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssgX E76ssgX). Qed.
Lemma M76ssgX : 363295464 mod 1048576 = 488168.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssgX E76ssgX). Qed.
Lemma E76ssgY : 363295462 = 1048576 * 346 + 488166.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssgY : 488166 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssgY : 363295462 / 1048576 = 346.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssgY E76ssgY). Qed.
Lemma M76ssgY : 363295462 mod 1048576 = 488166.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssgY E76ssgY). Qed.
Lemma E76ssg : 488166 + 2 = 488168.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssg : 363295464 = S (S 363295462).
Proof.
  rewrite <- (ADD2S 363295462).
  rewrite (Nat.div_mod_eq 363295464 1048576) at 1.
  rewrite D76ssgX, M76ssgX.
  rewrite (Nat.div_mod_eq 363295462 1048576).
  rewrite D76ssgY, M76ssgY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssg).
  reflexivity.
Qed.
Lemma REP76g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 363295462 ++ w
  = (1, 1) :: repeat (1, 2) 363295464 ++ w.
Proof. intro w. rewrite NUM76ssg. reflexivity. Qed.
Lemma NUM76tg1 : 182364134 = S (S (S 182364131)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tg2 : 1775501 = S 1775500.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tg3 : 182364132 = S 182364131.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssh : 1775501 = S (S 1775499).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1775499 ++ w
  = (1, 1) :: repeat (1, 2) 1775501 ++ w.
Proof. intro w. rewrite NUM76ssh. reflexivity. Qed.
Lemma NUM76th1 : 665763 = S (S (S 665760)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76th2 : 420911 = S 420910.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76th3 : 665761 = S 665760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssi : 4216768 = S (S 4216766).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4216766 ++ w
  = (1, 1) :: repeat (1, 2) 4216768 ++ w.
Proof. intro w. rewrite NUM76ssi. reflexivity. Qed.
Lemma NUM76ti1 : 2196412 = S (S (S 2196409)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ti2 : 48259 = S 48258.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ti3 : 2196410 = S 2196409.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssj : 248762 = S (S 248760).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 248760 ++ w
  = (1, 1) :: repeat (1, 2) 248762 ++ w.
Proof. intro w. rewrite NUM76ssj. reflexivity. Qed.
Lemma NUM76tj1 : 128570 = S (S (S 128567)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tj2 : 13670 = S 13669.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tj3 : 128568 = S 128567.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssk : 497528 = S (S 497526).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 497526 ++ w
  = (1, 1) :: repeat (1, 2) 497528 ++ w.
Proof. intro w. rewrite NUM76ssk. reflexivity. Qed.
Lemma NUM76tk1 : 295003 = S (S (S 295000)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tk2 : 54987 = S 54986.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tk3 : 295001 = S 295000.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssl : 8433540 = S (S 8433538).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8433538 ++ w
  = (1, 1) :: repeat (1, 2) 8433540 ++ w.
Proof. intro w. rewrite NUM76ssl. reflexivity. Qed.
Lemma NUM76tl1 : 4620461 = S (S (S 4620458)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tl2 : 1180085 = S 1180084.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tl3 : 4620459 = S 4620458.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssm : 1180085 = S (S 1180083).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1180083 ++ w
  = (1, 1) :: repeat (1, 2) 1180085 ++ w.
Proof. intro w. rewrite NUM76ssm. reflexivity. Qed.
Lemma NUM76tm1 : 608482 = S (S (S 608479)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tm2 : 80621 = S 80620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tm3 : 608480 = S 608479.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssn : 19127372 = S (S 19127370).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 19127370 ++ w
  = (1, 1) :: repeat (1, 2) 19127372 ++ w.
Proof. intro w. rewrite NUM76ssn. reflexivity. Qed.
Lemma NUM76tn1 : 10793714 = S (S (S 10793711)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tn2 : 1304828 = S 1304827.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tn3 : 10793712 = S 10793711.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76sso : 1304828 = S (S 1304826).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1304826 ++ w
  = (1, 1) :: repeat (1, 2) 1304828 ++ w.
Proof. intro w. rewrite NUM76sso. reflexivity. Qed.
Lemma NUM76to1 : 322495 = S (S (S 322492)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76to2 : 161633 = S 161632.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76to3 : 322493 = S 322492.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssp : 2932154 = S (S 2932152).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2932152 ++ w
  = (1, 1) :: repeat (1, 2) 2932154 ++ w.
Proof. intro w. rewrite NUM76ssp. reflexivity. Qed.
Lemma NUM76tp1 : 1466461 = S (S (S 1466458)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tp2 : 53883 = S 53882.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tp3 : 1466459 = S 1466458.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssq : 215544 = S (S 215542).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 215542 ++ w
  = (1, 1) :: repeat (1, 2) 215544 ++ w.
Proof. intro w. rewrite NUM76ssq. reflexivity. Qed.
Lemma NUM76tq1 : 155495 = S (S (S 155492)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tq2 : 26849 = S 26848.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tq3 : 155493 = S 155492.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssr : 38254748 = S (S 38254746).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 38254746 ++ w
  = (1, 1) :: repeat (1, 2) 38254748 ++ w.
Proof. intro w. rewrite NUM76ssr. reflexivity. Qed.
Lemma NUM76tr1 : 21447117 = S (S (S 21447114)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tr2 : 6576371 = S 6576370.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tr3 : 21447115 = S 21447114.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76sss : 6576371 = S (S 6576369).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6576369 ++ w
  = (1, 1) :: repeat (1, 2) 6576371 ++ w.
Proof. intro w. rewrite NUM76sss. reflexivity. Qed.
Lemma NUM76ts1 : 3465040 = S (S (S 3465037)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ts2 : 269246 = S 269245.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ts3 : 3465038 = S 3465037.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76sst : 269246 = S (S 269244).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 269244 ++ w
  = (1, 1) :: repeat (1, 2) 269246 ++ w.
Proof. intro w. rewrite NUM76sst. reflexivity. Qed.
Lemma NUM76tt1 : 33166 = S (S (S 33163)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tt2 : 8503 = S 8502.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tt3 : 33164 = S 33163.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssu : 538496 = S (S 538494).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 538494 ++ w
  = (1, 1) :: repeat (1, 2) 538496 ++ w.
Proof. intro w. rewrite NUM76ssu. reflexivity. Qed.
Lemma NUM76tu1 : 285403 = S (S (S 285400)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tu2 : 17673 = S 17672.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tu3 : 285401 = S 285400.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssvX : 239045845246 = 1048576 * 227971 + 925950.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssvX : 925950 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssvX : 239045845246 / 1048576 = 227971.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssvX E76ssvX). Qed.
Lemma M76ssvX : 239045845246 mod 1048576 = 925950.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssvX E76ssvX). Qed.
Lemma E76ssvY : 239045845244 = 1048576 * 227971 + 925948.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssvY : 925948 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssvY : 239045845244 / 1048576 = 227971.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssvY E76ssvY). Qed.
Lemma M76ssvY : 239045845244 mod 1048576 = 925948.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssvY E76ssvY). Qed.
Lemma E76ssv : 925948 + 2 = 925950.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssv : 239045845246 = S (S 239045845244).
Proof.
  rewrite <- (ADD2S 239045845244).
  rewrite (Nat.div_mod_eq 239045845246 1048576) at 1.
  rewrite D76ssvX, M76ssvX.
  rewrite (Nat.div_mod_eq 239045845244 1048576).
  rewrite D76ssvY, M76ssvY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssv).
  reflexivity.
Qed.
Lemma REP76v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 239045845244 ++ w
  = (1, 1) :: repeat (1, 2) 239045845246 ++ w.
Proof. intro w. rewrite NUM76ssv. reflexivity. Qed.
Lemma NUM76tv1 : 149080630235 = S (S (S 149080630232)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tv2 : 21500505865 = S 21500505864.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tv3 : 149080630233 = S 149080630232.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76sswX : 21500505865 = 1048576 * 20504 + 503561.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76sswX : 503561 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76sswX : 21500505865 / 1048576 = 20504.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76sswX E76sswX). Qed.
Lemma M76sswX : 21500505865 mod 1048576 = 503561.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76sswX E76sswX). Qed.
Lemma E76sswY : 21500505863 = 1048576 * 20504 + 503559.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76sswY : 503559 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76sswY : 21500505863 / 1048576 = 20504.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76sswY E76sswY). Qed.
Lemma M76sswY : 21500505863 mod 1048576 = 503559.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76sswY E76sswY). Qed.
Lemma E76ssw : 503559 + 2 = 503561.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssw : 21500505865 = S (S 21500505863).
Proof.
  rewrite <- (ADD2S 21500505863).
  rewrite (Nat.div_mod_eq 21500505865 1048576) at 1.
  rewrite D76sswX, M76sswX.
  rewrite (Nat.div_mod_eq 21500505863 1048576).
  rewrite D76sswY, M76sswY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssw).
  reflexivity.
Qed.
Lemma REP76w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 21500505863 ++ w
  = (1, 1) :: repeat (1, 2) 21500505865 ++ w.
Proof. intro w. rewrite NUM76ssw. reflexivity. Qed.
Lemma NUM76tw1 : 1979593642 = S (S (S 1979593639)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tw2 : 726590931 = S 726590930.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tw3 : 1979593640 = S 1979593639.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssxX : 726590931 = 1048576 * 692 + 976339.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssxX : 976339 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssxX : 726590931 / 1048576 = 692.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssxX E76ssxX). Qed.
Lemma M76ssxX : 726590931 mod 1048576 = 976339.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssxX E76ssxX). Qed.
Lemma E76ssxY : 726590929 = 1048576 * 692 + 976337.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssxY : 976337 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssxY : 726590929 / 1048576 = 692.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssxY E76ssxY). Qed.
Lemma M76ssxY : 726590929 mod 1048576 = 976337.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssxY E76ssxY). Qed.
Lemma E76ssx : 976337 + 2 = 976339.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssx : 726590931 = S (S 726590929).
Proof.
  rewrite <- (ADD2S 726590929).
  rewrite (Nat.div_mod_eq 726590931 1048576) at 1.
  rewrite D76ssxX, M76ssxX.
  rewrite (Nat.div_mod_eq 726590929 1048576).
  rewrite D76ssxY, M76ssxY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssx).
  reflexivity.
Qed.
Lemma REP76x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 726590929 ++ w
  = (1, 1) :: repeat (1, 2) 726590931 ++ w.
Proof. intro w. rewrite NUM76ssx. reflexivity. Qed.
Lemma NUM76tx1 : 402043729 = S (S (S 402043726)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tx2 : 84803871 = S 84803870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tx3 : 402043727 = S 402043726.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssyX : 84803871 = 1048576 * 80 + 917791.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssyX : 917791 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssyX : 84803871 / 1048576 = 80.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssyX E76ssyX). Qed.
Lemma M76ssyX : 84803871 mod 1048576 = 917791.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssyX E76ssyX). Qed.
Lemma E76ssyY : 84803869 = 1048576 * 80 + 917789.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssyY : 917789 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssyY : 84803869 / 1048576 = 80.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssyY E76ssyY). Qed.
Lemma M76ssyY : 84803869 mod 1048576 = 917789.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssyY E76ssyY). Qed.
Lemma E76ssy : 917789 + 2 = 917791.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssy : 84803871 = S (S 84803869).
Proof.
  rewrite <- (ADD2S 84803869).
  rewrite (Nat.div_mod_eq 84803871 1048576) at 1.
  rewrite D76ssyX, M76ssyX.
  rewrite (Nat.div_mod_eq 84803869 1048576).
  rewrite D76ssyY, M76ssyY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssy).
  reflexivity.
Qed.
Lemma REP76y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 84803869 ++ w
  = (1, 1) :: repeat (1, 2) 84803871 ++ w.
Proof. intro w. rewrite NUM76ssy. reflexivity. Qed.
Lemma NUM76ty1 : 51407494 = S (S (S 51407491)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ty2 : 8425922 = S 8425921.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ty3 : 51407492 = S 51407491.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssz : 8425922 = S (S 8425920).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8425920 ++ w
  = (1, 1) :: repeat (1, 2) 8425922 ++ w.
Proof. intro w. rewrite NUM76ssz. reflexivity. Qed.
Lemma NUM76tz1 : 1103873 = S (S (S 1103870)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tz2 : 687420 = S 687419.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tz3 : 1103871 = S 1103870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssaaX : 43001011734 = 1048576 * 41008 + 1007126.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssaaX : 1007126 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssaaX : 43001011734 / 1048576 = 41008.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssaaX E76ssaaX). Qed.
Lemma M76ssaaX : 43001011734 mod 1048576 = 1007126.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssaaX E76ssaaX). Qed.
Lemma E76ssaaY : 43001011732 = 1048576 * 41008 + 1007124.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssaaY : 1007124 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssaaY : 43001011732 / 1048576 = 41008.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssaaY E76ssaaY). Qed.
Lemma M76ssaaY : 43001011732 mod 1048576 = 1007124.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssaaY E76ssaaY). Qed.
Lemma E76ssaa : 1007124 + 2 = 1007126.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssaa : 43001011734 = S (S 43001011732).
Proof.
  rewrite <- (ADD2S 43001011732).
  rewrite (Nat.div_mod_eq 43001011734 1048576) at 1.
  rewrite D76ssaaX, M76ssaaX.
  rewrite (Nat.div_mod_eq 43001011732 1048576).
  rewrite D76ssaaY, M76ssaaY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssaa).
  reflexivity.
Qed.
Lemma REP76aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 43001011732 ++ w
  = (1, 1) :: repeat (1, 2) 43001011734 ++ w.
Proof. intro w. rewrite NUM76ssaa. reflexivity. Qed.
Lemma NUM76taa1 : 22026917642 = S (S (S 22026917639)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taa2 : 1685617849 = S 1685617848.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taa3 : 22026917640 = S 22026917639.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssabX : 1685617849 = 1048576 * 1607 + 556217.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssabX : 556217 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssabX : 1685617849 / 1048576 = 1607.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssabX E76ssabX). Qed.
Lemma M76ssabX : 1685617849 mod 1048576 = 556217.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssabX E76ssabX). Qed.
Lemma E76ssabY : 1685617847 = 1048576 * 1607 + 556215.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssabY : 556215 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssabY : 1685617847 / 1048576 = 1607.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssabY E76ssabY). Qed.
Lemma M76ssabY : 1685617847 mod 1048576 = 556215.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssabY E76ssabY). Qed.
Lemma E76ssab : 556215 + 2 = 556217.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssab : 1685617849 = S (S 1685617847).
Proof.
  rewrite <- (ADD2S 1685617847).
  rewrite (Nat.div_mod_eq 1685617849 1048576) at 1.
  rewrite D76ssabX, M76ssabX.
  rewrite (Nat.div_mod_eq 1685617847 1048576).
  rewrite D76ssabY, M76ssabY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssab).
  reflexivity.
Qed.
Lemma REP76ab : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1685617847 ++ w
  = (1, 1) :: repeat (1, 2) 1685617849 ++ w.
Proof. intro w. rewrite NUM76ssab. reflexivity. Qed.
Lemma NUM76tab1 : 896198677 = S (S (S 896198674)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tab2 : 119359518 = S 119359517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tab3 : 896198675 = S 896198674.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssacX : 119359518 = 1048576 * 113 + 870430.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssacX : 870430 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssacX : 119359518 / 1048576 = 113.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssacX E76ssacX). Qed.
Lemma M76ssacX : 119359518 mod 1048576 = 870430.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssacX E76ssacX). Qed.
Lemma E76ssacY : 119359516 = 1048576 * 113 + 870428.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssacY : 870428 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssacY : 119359516 / 1048576 = 113.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssacY E76ssacY). Qed.
Lemma M76ssacY : 119359516 mod 1048576 = 870428.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssacY E76ssacY). Qed.
Lemma E76ssac : 870428 + 2 = 870430.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssac : 119359518 = S (S 119359516).
Proof.
  rewrite <- (ADD2S 119359516).
  rewrite (Nat.div_mod_eq 119359518 1048576) at 1.
  rewrite D76ssacX, M76ssacX.
  rewrite (Nat.div_mod_eq 119359516 1048576).
  rewrite D76ssacY, M76ssacY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssac).
  reflexivity.
Qed.
Lemma REP76ac : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 119359516 ++ w
  = (1, 1) :: repeat (1, 2) 119359518 ++ w.
Proof. intro w. rewrite NUM76ssac. reflexivity. Qed.
Lemma NUM76tac1 : 17955719 = S (S (S 17955716)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tac2 : 9113342 = S 9113341.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tac3 : 17955717 = S 17955716.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssadX : 256674758 = 1048576 * 244 + 822214.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssadX : 822214 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssadX : 256674758 / 1048576 = 244.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssadX E76ssadX). Qed.
Lemma M76ssadX : 256674758 mod 1048576 = 822214.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssadX E76ssadX). Qed.
Lemma E76ssadY : 256674756 = 1048576 * 244 + 822212.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssadY : 822212 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssadY : 256674756 / 1048576 = 244.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssadY E76ssadY). Qed.
Lemma M76ssadY : 256674756 mod 1048576 = 822212.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssadY E76ssadY). Qed.
Lemma E76ssad : 822212 + 2 = 822214.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssad : 256674758 = S (S 256674756).
Proof.
  rewrite <- (ADD2S 256674756).
  rewrite (Nat.div_mod_eq 256674758 1048576) at 1.
  rewrite D76ssadX, M76ssadX.
  rewrite (Nat.div_mod_eq 256674756 1048576).
  rewrite D76ssadY, M76ssadY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssad).
  reflexivity.
Qed.
Lemma REP76ad : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 256674756 ++ w
  = (1, 1) :: repeat (1, 2) 256674758 ++ w.
Proof. intro w. rewrite NUM76ssad. reflexivity. Qed.
Lemma NUM76tad1 : 128472860 = S (S (S 128472857)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tad2 : 109481 = S 109480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tad3 : 128472858 = S 128472857.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssae : 239532 = S (S 239530).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ae : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 239530 ++ w
  = (1, 1) :: repeat (1, 2) 239532 ++ w.
Proof. intro w. rewrite NUM76ssae. reflexivity. Qed.
Lemma NUM76tae1 : 119981 = S (S (S 119978)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tae2 : 211 = S 210.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tae3 : 119979 = S 119978.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssaf : 517012 = S (S 517010).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76af : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 517010 ++ w
  = (1, 1) :: repeat (1, 2) 517012 ++ w.
Proof. intro w. rewrite NUM76ssaf. reflexivity. Qed.
Lemma NUM76taf1 : 285428 = S (S (S 285425)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taf2 : 26691 = S 26690.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taf3 : 285426 = S 285425.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssag : 1034028 = S (S 1034026).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ag : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1034026 ++ w
  = (1, 1) :: repeat (1, 2) 1034028 ++ w.
Proof. intro w. rewrite NUM76ssag. reflexivity. Qed.
Lemma NUM76tag1 : 631309 = S (S (S 631306)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tag2 : 117747 = S 117746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tag3 : 631307 = S 631306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssah : 2463872 = S (S 2463870).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ah : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2463870 ++ w
  = (1, 1) :: repeat (1, 2) 2463872 ++ w.
Proof. intro w. rewrite NUM76ssah. reflexivity. Qed.
Lemma NUM76tah1 : 1273148 = S (S (S 1273145)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tah2 : 162851 = S 162850.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tah3 : 1273146 = S 1273145.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssai : 336888 = S (S 336886).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ai : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 336886 ++ w
  = (1, 1) :: repeat (1, 2) 336888 ++ w.
Proof. intro w. rewrite NUM76ssai. reflexivity. Qed.
Lemma NUM76tai1 : 178713 = S (S (S 178710)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tai2 : 10794 = S 10793.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tai3 : 178711 = S 178710.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssaj : 4927748 = S (S 4927746).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76aj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4927746 ++ w
  = (1, 1) :: repeat (1, 2) 4927748 ++ w.
Proof. intro w. rewrite NUM76ssaj. reflexivity. Qed.
Lemma NUM76taj1 : 2737537 = S (S (S 2737534)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taj2 : 690273 = S 690272.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taj3 : 2737535 = S 2737534.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssak : 690273 = S (S 690271).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ak : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 690271 ++ w
  = (1, 1) :: repeat (1, 2) 690273 ++ w.
Proof. intro w. rewrite NUM76ssak. reflexivity. Qed.
Lemma NUM76tak1 : 450706 = S (S (S 450703)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tak2 : 56958 = S 56957.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tak3 : 450704 = S 450703.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssal : 11212488 = S (S 11212486).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76al : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11212486 ++ w
  = (1, 1) :: repeat (1, 2) 11212488 ++ w.
Proof. intro w. rewrite NUM76ssal. reflexivity. Qed.
Lemma NUM76tal1 : 6308298 = S (S (S 6308295)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tal2 : 795298 = S 795297.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tal3 : 6308296 = S 6308295.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssam : 795298 = S (S 795296).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76am : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 795296 ++ w
  = (1, 1) :: repeat (1, 2) 795298 ++ w.
Proof. intro w. rewrite NUM76ssam. reflexivity. Qed.
Lemma NUM76tam1 : 231763 = S (S (S 231760)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tam2 : 131229 = S 131228.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tam3 : 231761 = S 231760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssan : 1822362 = S (S 1822360).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76an : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1822360 ++ w
  = (1, 1) :: repeat (1, 2) 1822362 ++ w.
Proof. intro w. rewrite NUM76ssan. reflexivity. Qed.
Lemma NUM76tan1 : 926527 = S (S (S 926524)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tan2 : 25981 = S 25980.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tan3 : 926525 = S 926524.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssao : 220682 = S (S 220680).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ao : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 220680 ++ w
  = (1, 1) :: repeat (1, 2) 220682 ++ w.
Proof. intro w. rewrite NUM76ssao. reflexivity. Qed.
Lemma NUM76tao1 : 148604 = S (S (S 148601)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tao2 : 32275 = S 32274.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tao3 : 148602 = S 148601.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssap : 22424980 = S (S 22424978).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ap : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 22424978 ++ w
  = (1, 1) :: repeat (1, 2) 22424980 ++ w.
Proof. intro w. rewrite NUM76ssap. reflexivity. Qed.
Lemma NUM76tap1 : 12285461 = S (S (S 12285458)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tap2 : 3766115 = S 3766114.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tap3 : 12285459 = S 12285458.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssaq : 3766115 = S (S 3766113).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76aq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3766113 ++ w
  = (1, 1) :: repeat (1, 2) 3766115 ++ w.
Proof. intro w. rewrite NUM76ssaq. reflexivity. Qed.
Lemma NUM76taq1 : 2263730 = S (S (S 2263727)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taq2 : 304733 = S 304732.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taq3 : 2263728 = S 2263727.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssar : 304733 = S (S 304731).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ar : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 304731 ++ w
  = (1, 1) :: repeat (1, 2) 304733 ++ w.
Proof. intro w. rewrite NUM76ssar. reflexivity. Qed.
Lemma NUM76tar1 : 64553 = S (S (S 64550)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tar2 : 33448 = S 33447.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tar3 : 64551 = S 64550.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssas : 674022 = S (S 674020).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76as : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 674020 ++ w
  = (1, 1) :: repeat (1, 2) 674022 ++ w.
Proof. intro w. rewrite NUM76ssas. reflexivity. Qed.
Lemma NUM76tas1 : 338181 = S (S (S 338178)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tas2 : 4029 = S 4028.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tas3 : 338179 = S 338178.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssatX : 3515365822 = 1048576 * 3352 + 539070.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssatX : 539070 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssatX : 3515365822 / 1048576 = 3352.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssatX E76ssatX). Qed.
Lemma M76ssatX : 3515365822 mod 1048576 = 539070.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssatX E76ssatX). Qed.
Lemma E76ssatY : 3515365820 = 1048576 * 3352 + 539068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssatY : 539068 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssatY : 3515365820 / 1048576 = 3352.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssatY E76ssatY). Qed.
Lemma M76ssatY : 3515365820 mod 1048576 = 539068.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssatY E76ssatY). Qed.
Lemma E76ssat : 539068 + 2 = 539070.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssat : 3515365822 = S (S 3515365820).
Proof.
  rewrite <- (ADD2S 3515365820).
  rewrite (Nat.div_mod_eq 3515365822 1048576) at 1.
  rewrite D76ssatX, M76ssatX.
  rewrite (Nat.div_mod_eq 3515365820 1048576).
  rewrite D76ssatY, M76ssatY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssat).
  reflexivity.
Qed.
Lemma REP76at : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3515365820 ++ w
  = (1, 1) :: repeat (1, 2) 3515365822 ++ w.
Proof. intro w. rewrite NUM76ssat. reflexivity. Qed.
Lemma NUM76tat1 : 2198967369 = S (S (S 2198967366)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tat2 : 299289319 = S 299289318.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tat3 : 2198967367 = S 2198967366.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssauX : 299289319 = 1048576 * 285 + 445159.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssauX : 445159 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssauX : 299289319 / 1048576 = 285.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssauX E76ssauX). Qed.
Lemma M76ssauX : 299289319 mod 1048576 = 445159.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssauX E76ssauX). Qed.
Lemma E76ssauY : 299289317 = 1048576 * 285 + 445157.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssauY : 445157 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssauY : 299289317 / 1048576 = 285.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssauY E76ssauY). Qed.
Lemma M76ssauY : 299289317 mod 1048576 = 445157.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssauY E76ssauY). Qed.
Lemma E76ssau : 445157 + 2 = 445159.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssau : 299289319 = S (S 299289317).
Proof.
  rewrite <- (ADD2S 299289317).
  rewrite (Nat.div_mod_eq 299289319 1048576) at 1.
  rewrite D76ssauX, M76ssauX.
  rewrite (Nat.div_mod_eq 299289317 1048576).
  rewrite D76ssauY, M76ssauY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssau).
  reflexivity.
Qed.
Lemma REP76au : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 299289317 ++ w
  = (1, 1) :: repeat (1, 2) 299289319 ++ w.
Proof. intro w. rewrite NUM76ssau. reflexivity. Qed.
Lemma NUM76tau1 : 49603191 = S (S (S 49603188)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tau2 : 29957214 = S 29957213.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tau3 : 49603189 = S 49603188.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssavX : 648181832 = 1048576 * 618 + 161864.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssavX : 161864 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssavX : 648181832 / 1048576 = 618.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssavX E76ssavX). Qed.
Lemma M76ssavX : 648181832 mod 1048576 = 161864.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssavX E76ssavX). Qed.
Lemma E76ssavY : 648181830 = 1048576 * 618 + 161862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssavY : 161862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssavY : 648181830 / 1048576 = 618.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssavY E76ssavY). Qed.
Lemma M76ssavY : 648181830 mod 1048576 = 161862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssavY E76ssavY). Qed.
Lemma E76ssav : 161862 + 2 = 161864.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssav : 648181832 = S (S 648181830).
Proof.
  rewrite <- (ADD2S 648181830).
  rewrite (Nat.div_mod_eq 648181832 1048576) at 1.
  rewrite D76ssavX, M76ssavX.
  rewrite (Nat.div_mod_eq 648181830 1048576).
  rewrite D76ssavY, M76ssavY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssav).
  reflexivity.
Qed.
Lemma REP76av : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 648181830 ++ w
  = (1, 1) :: repeat (1, 2) 648181832 ++ w.
Proof. intro w. rewrite NUM76ssav. reflexivity. Qed.
Lemma NUM76tav1 : 329246533 = S (S (S 329246530)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tav2 : 4072330 = S 4072329.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tav3 : 329246531 = S 329246530.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssaw : 4072330 = S (S 4072328).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76aw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4072328 ++ w
  = (1, 1) :: repeat (1, 2) 4072330 ++ w.
Proof. intro w. rewrite NUM76ssaw. reflexivity. Qed.
Lemma NUM76taw1 : 1399851 = S (S (S 1399848)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taw2 : 843614 = S 843613.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taw3 : 1399849 = S 1399848.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssax : 9544514 = S (S 9544512).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ax : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9544512 ++ w
  = (1, 1) :: repeat (1, 2) 9544514 ++ w.
Proof. intro w. rewrite NUM76ssax. reflexivity. Qed.
Lemma NUM76tax1 : 4915944 = S (S (S 4915941)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tax2 : 101602 = S 101601.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tax3 : 4915942 = S 4915941.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssay : 203208 = S (S 203206).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ay : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 203206 ++ w
  = (1, 1) :: repeat (1, 2) 203208 ++ w.
Proof. intro w. rewrite NUM76ssay. reflexivity. Qed.
Lemma NUM76tay1 : 103173 = S (S (S 103170)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tay2 : 10913 = S 10912.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tay3 : 103171 = S 103170.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssaz : 444102 = S (S 444100).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76az : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 444100 ++ w
  = (1, 1) :: repeat (1, 2) 444102 ++ w.
Proof. intro w. rewrite NUM76ssaz. reflexivity. Qed.
Lemma NUM76taz1 : 246872 = S (S (S 246869)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taz2 : 27365 = S 27364.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76taz3 : 246870 = S 246869.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssba : 888208 = S (S 888206).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76ba : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 888206 ++ w
  = (1, 1) :: repeat (1, 2) 888208 ++ w.
Proof. intro w. rewrite NUM76ssba. reflexivity. Qed.
Lemma NUM76tba1 : 509127 = S (S (S 509124)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tba2 : 127115 = S 127114.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tba3 : 509125 = S 509124.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbb : 19089032 = S (S 19089030).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 19089030 ++ w
  = (1, 1) :: repeat (1, 2) 19089032 ++ w.
Proof. intro w. rewrite NUM76ssbb. reflexivity. Qed.
Lemma NUM76tbb1 : 11186209 = S (S (S 11186206)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbb2 : 2031313 = S 2031312.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbb3 : 11186207 = S 11186206.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbc : 2031313 = S (S 2031311).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2031311 ++ w
  = (1, 1) :: repeat (1, 2) 2031313 ++ w.
Proof. intro w. rewrite NUM76ssbc. reflexivity. Qed.
Lemma NUM76tbc1 : 1192998 = S (S (S 1192995)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbc2 : 153913 = S 153912.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbc3 : 1192996 = S 1192995.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbd : 318884 = S (S 318882).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 318882 ++ w
  = (1, 1) :: repeat (1, 2) 318884 ++ w.
Proof. intro w. rewrite NUM76ssbd. reflexivity. Qed.
Lemma NUM76tbd1 : 159539 = S (S (S 159536)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbd2 : 2861 = S 2860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbd3 : 159537 = S 159536.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E76ssbeX : 45301648 = 1048576 * 43 + 212880.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssbeX : 212880 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssbeX : 45301648 / 1048576 = 43.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssbeX E76ssbeX). Qed.
Lemma M76ssbeX : 45301648 mod 1048576 = 212880.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssbeX E76ssbeX). Qed.
Lemma E76ssbeY : 45301646 = 1048576 * 43 + 212878.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76ssbeY : 212878 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76ssbeY : 45301646 / 1048576 = 43.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76ssbeY E76ssbeY). Qed.
Lemma M76ssbeY : 45301646 mod 1048576 = 212878.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76ssbeY E76ssbeY). Qed.
Lemma E76ssbe : 212878 + 2 = 212880.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM76ssbe : 45301648 = S (S 45301646).
Proof.
  rewrite <- (ADD2S 45301646).
  rewrite (Nat.div_mod_eq 45301648 1048576) at 1.
  rewrite D76ssbeX, M76ssbeX.
  rewrite (Nat.div_mod_eq 45301646 1048576).
  rewrite D76ssbeY, M76ssbeY.
  rewrite <- Nat.add_assoc.
  rewrite (E76ssbe).
  reflexivity.
Qed.
Lemma REP76be : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 45301646 ++ w
  = (1, 1) :: repeat (1, 2) 45301648 ++ w.
Proof. intro w. rewrite NUM76ssbe. reflexivity. Qed.
Lemma NUM76tbe1 : 23151662 = S (S (S 23151659)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbe2 : 2278712 = S 2278711.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbe3 : 23151660 = S 23151659.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbf : 2278712 = S (S 2278710).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2278710 ++ w
  = (1, 1) :: repeat (1, 2) 2278712 ++ w.
Proof. intro w. rewrite NUM76ssbf. reflexivity. Qed.
Lemma NUM76tbf1 : 707935 = S (S (S 707932)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbf2 : 367664 = S 367663.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbf3 : 707933 = S 707932.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbg : 5265362 = S (S 5265360).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5265360 ++ w
  = (1, 1) :: repeat (1, 2) 5265362 ++ w.
Proof. intro w. rewrite NUM76ssbg. reflexivity. Qed.
Lemma NUM76tbg1 : 2646376 = S (S (S 2646373)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbg2 : 35137 = S 35136.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbg3 : 2646374 = S 2646373.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbh : 315328 = S (S 315326).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 315326 ++ w
  = (1, 1) :: repeat (1, 2) 315328 ++ w.
Proof. intro w. rewrite NUM76ssbh. reflexivity. Qed.
Lemma NUM76tbh1 : 189499 = S (S (S 189496)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbh2 : 47175 = S 47174.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbh3 : 189497 = S 189496.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76ssbi : 725806 = S (S 725804).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP76bi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 725804 ++ w
  = (1, 1) :: repeat (1, 2) 725806 ++ w.
Proof. intro w. rewrite NUM76ssbi. reflexivity. Qed.
Lemma NUM76tbi1 : 409682 = S (S (S 409679)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbi2 : 54604 = S 54603.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM76tbi3 : 409680 = S 409679.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
