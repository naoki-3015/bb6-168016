Require Import List Arith Lia.
Require Import Grind35h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE67 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen67.py).   *)
Lemma E67ssaX : 11761035288 = 1048576 * 11216 + 206872.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssaX : 206872 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssaX : 11761035288 / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssaX E67ssaX). Qed.
Lemma M67ssaX : 11761035288 mod 1048576 = 206872.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssaX E67ssaX). Qed.
Lemma E67ssaY : 11761035286 = 1048576 * 11216 + 206870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssaY : 206870 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssaY : 11761035286 / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssaY E67ssaY). Qed.
Lemma M67ssaY : 11761035286 mod 1048576 = 206870.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssaY E67ssaY). Qed.
Lemma E67ssa : 206870 + 2 = 206872.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM67ssa : 11761035288 = S (S 11761035286).
Proof.
  rewrite <- (ADD2S 11761035286).
  rewrite (Nat.div_mod_eq 11761035288 1048576) at 1.
  rewrite D67ssaX, M67ssaX.
  rewrite (Nat.div_mod_eq 11761035286 1048576).
  rewrite D67ssaY, M67ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E67ssa).
  reflexivity.
Qed.
Lemma REP67a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11761035286 ++ w
  = (1, 1) :: repeat (1, 2) 11761035288 ++ w.
Proof. intro w. rewrite NUM67ssa. reflexivity. Qed.
Lemma NUM67ta1 : 6562513644 = S (S (S 6562513641)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ta2 : 842830717 = S 842830716.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ta3 : 6562513642 = S 6562513641.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E67ssbX : 842830717 = 1048576 * 803 + 824189.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssbX : 824189 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssbX : 842830717 / 1048576 = 803.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssbX E67ssbX). Qed.
Lemma M67ssbX : 842830717 mod 1048576 = 824189.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssbX E67ssbX). Qed.
Lemma E67ssbY : 842830715 = 1048576 * 803 + 824187.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssbY : 824187 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssbY : 842830715 / 1048576 = 803.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssbY E67ssbY). Qed.
Lemma M67ssbY : 842830715 mod 1048576 = 824187.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssbY E67ssbY). Qed.
Lemma E67ssb : 824187 + 2 = 824189.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM67ssb : 842830717 = S (S 842830715).
Proof.
  rewrite <- (ADD2S 842830715).
  rewrite (Nat.div_mod_eq 842830717 1048576) at 1.
  rewrite D67ssbX, M67ssbX.
  rewrite (Nat.div_mod_eq 842830715 1048576).
  rewrite D67ssbY, M67ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E67ssb).
  reflexivity.
Qed.
Lemma REP67b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 842830715 ++ w
  = (1, 1) :: repeat (1, 2) 842830717 ++ w.
Proof. intro w. rewrite NUM67ssb. reflexivity. Qed.
Lemma NUM67tb1 : 63025383 = S (S (S 63025380)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tb2 : 11807027 = S 11807026.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tb3 : 63025381 = S 63025380.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssc : 11807027 = S (S 11807025).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11807025 ++ w
  = (1, 1) :: repeat (1, 2) 11807027 ++ w.
Proof. intro w. rewrite NUM67ssc. reflexivity. Qed.
Lemma NUM67tc1 : 7507436 = S (S (S 7507433)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tc2 : 852443 = S 852442.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tc3 : 7507434 = S 7507433.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssd : 852443 = S (S 852441).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 852441 ++ w
  = (1, 1) :: repeat (1, 2) 852443 ++ w.
Proof. intro w. rewrite NUM67ssd. reflexivity. Qed.
Lemma NUM67td1 : 349099 = S (S (S 349096)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67td2 : 218947 = S 218946.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67td3 : 349097 = S 349096.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67sse : 2053988 = S (S 2053986).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2053986 ++ w
  = (1, 1) :: repeat (1, 2) 2053988 ++ w.
Proof. intro w. rewrite NUM67sse. reflexivity. Qed.
Lemma NUM67te1 : 1071390 = S (S (S 1071387)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67te2 : 24705 = S 24704.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67te3 : 1071388 = S 1071387.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssf : 197918 = S (S 197916).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 197916 ++ w
  = (1, 1) :: repeat (1, 2) 197918 ++ w.
Proof. intro w. rewrite NUM67ssf. reflexivity. Qed.
Lemma NUM67tf1 : 147552 = S (S (S 147549)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tf2 : 32379 = S 32378.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tf3 : 147550 = S 147549.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E67ssgX : 1725072764 = 1048576 * 1645 + 165244.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssgX : 165244 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssgX : 1725072764 / 1048576 = 1645.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssgX E67ssgX). Qed.
Lemma M67ssgX : 1725072764 mod 1048576 = 165244.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssgX E67ssgX). Qed.
Lemma E67ssgY : 1725072762 = 1048576 * 1645 + 165242.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssgY : 165242 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssgY : 1725072762 / 1048576 = 1645.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssgY E67ssgY). Qed.
Lemma M67ssgY : 1725072762 mod 1048576 = 165242.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssgY E67ssgY). Qed.
Lemma E67ssg : 165242 + 2 = 165244.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM67ssg : 1725072764 = S (S 1725072762).
Proof.
  rewrite <- (ADD2S 1725072762).
  rewrite (Nat.div_mod_eq 1725072764 1048576) at 1.
  rewrite D67ssgX, M67ssgX.
  rewrite (Nat.div_mod_eq 1725072762 1048576).
  rewrite D67ssgY, M67ssgY.
  rewrite <- Nat.add_assoc.
  rewrite (E67ssg).
  reflexivity.
Qed.
Lemma REP67g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1725072762 ++ w
  = (1, 1) :: repeat (1, 2) 1725072764 ++ w.
Proof. intro w. rewrite NUM67ssg. reflexivity. Qed.
Lemma NUM67tg1 : 866444775 = S (S (S 866444772)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tg2 : 13501596 = S 13501595.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tg3 : 866444773 = S 866444772.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssh : 13501596 = S (S 13501594).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13501594 ++ w
  = (1, 1) :: repeat (1, 2) 13501596 ++ w.
Proof. intro w. rewrite NUM67ssh. reflexivity. Qed.
Lemma NUM67th1 : 4107979 = S (S (S 4107976)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67th2 : 2383631 = S 2383630.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67th3 : 4107977 = S 4107976.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssi : 31111174 = S (S 31111172).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 31111172 ++ w
  = (1, 1) :: repeat (1, 2) 31111174 ++ w.
Proof. intro w. rewrite NUM67ssi. reflexivity. Qed.
Lemma NUM67ti1 : 15885227 = S (S (S 15885224)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ti2 : 395839 = S 395838.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ti3 : 15885225 = S 15885224.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssj : 395839 = S (S 395837).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 395837 ++ w
  = (1, 1) :: repeat (1, 2) 395839 ++ w.
Proof. intro w. rewrite NUM67ssj. reflexivity. Qed.
Lemma NUM67tj1 : 280709 = S (S (S 280706)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tj2 : 73311 = S 73310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tj3 : 280707 = S 280706.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssk : 925766 = S (S 925764).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 925764 ++ w
  = (1, 1) :: repeat (1, 2) 925766 ++ w.
Proof. intro w. rewrite NUM67ssk. reflexivity. Qed.
Lemma NUM67tk1 : 542465 = S (S (S 542462)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tk2 : 92372 = S 92371.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tk3 : 542463 = S 542462.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssl : 2209254 = S (S 2209252).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2209252 ++ w
  = (1, 1) :: repeat (1, 2) 2209254 ++ w.
Proof. intro w. rewrite NUM67ssl. reflexivity. Qed.
Lemma NUM67tl1 : 1120436 = S (S (S 1120433)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tl2 : 99108 = S 99107.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tl3 : 1120434 = S 1120433.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssm : 198542 = S (S 198540).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 198540 ++ w
  = (1, 1) :: repeat (1, 2) 198542 ++ w.
Proof. intro w. rewrite NUM67ssm. reflexivity. Qed.
Lemma NUM67tm1 : 99858 = S (S (S 99855)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tm2 : 546 = S 545.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tm3 : 99856 = S 99855.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E67ssnX : 71045854 = 1048576 * 67 + 791262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssnX : 791262 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssnX : 71045854 / 1048576 = 67.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssnX E67ssnX). Qed.
Lemma M67ssnX : 71045854 mod 1048576 = 791262.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssnX E67ssnX). Qed.
Lemma E67ssnY : 71045852 = 1048576 * 67 + 791260.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67ssnY : 791260 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67ssnY : 71045852 / 1048576 = 67.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67ssnY E67ssnY). Qed.
Lemma M67ssnY : 71045852 mod 1048576 = 791260.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67ssnY E67ssnY). Qed.
Lemma E67ssn : 791260 + 2 = 791262.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM67ssn : 71045854 = S (S 71045852).
Proof.
  rewrite <- (ADD2S 71045852).
  rewrite (Nat.div_mod_eq 71045854 1048576) at 1.
  rewrite D67ssnX, M67ssnX.
  rewrite (Nat.div_mod_eq 71045852 1048576).
  rewrite D67ssnY, M67ssnY.
  rewrite <- Nat.add_assoc.
  rewrite (E67ssn).
  reflexivity.
Qed.
Lemma REP67n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 71045852 ++ w
  = (1, 1) :: repeat (1, 2) 71045854 ++ w.
Proof. intro w. rewrite NUM67ssn. reflexivity. Qed.
Lemma NUM67tn1 : 35529686 = S (S (S 35529683)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tn2 : 2734385 = S 2734384.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tn3 : 35529684 = S 35529683.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67sso : 2734385 = S (S 2734383).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2734383 ++ w
  = (1, 1) :: repeat (1, 2) 2734385 ++ w.
Proof. intro w. rewrite NUM67sso. reflexivity. Qed.
Lemma NUM67to1 : 397087 = S (S (S 397084)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67to2 : 220711 = S 220710.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67to3 : 397085 = S 397084.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssp : 5865860 = S (S 5865858).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5865858 ++ w
  = (1, 1) :: repeat (1, 2) 5865860 ++ w.
Proof. intro w. rewrite NUM67ssp. reflexivity. Qed.
Lemma NUM67tp1 : 2955096 = S (S (S 2955093)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tp2 : 48517 = S 48516.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tp3 : 2955094 = S 2955093.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssq : 194080 = S (S 194078).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 194078 ++ w
  = (1, 1) :: repeat (1, 2) 194080 ++ w.
Proof. intro w. rewrite NUM67ssq. reflexivity. Qed.
Lemma NUM67tq1 : 117777 = S (S (S 117774)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tq2 : 32281 = S 32280.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tq3 : 117775 = S 117774.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssr : 441376 = S (S 441374).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 441374 ++ w
  = (1, 1) :: repeat (1, 2) 441376 ++ w.
Proof. intro w. rewrite NUM67ssr. reflexivity. Qed.
Lemma NUM67tr1 : 258646 = S (S (S 258643)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tr2 : 34016 = S 34015.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tr3 : 258644 = S 258643.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E67sssX : 142091712 = 1048576 * 135 + 533952.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67sssX : 533952 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67sssX : 142091712 / 1048576 = 135.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67sssX E67sssX). Qed.
Lemma M67sssX : 142091712 mod 1048576 = 533952.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67sssX E67sssX). Qed.
Lemma E67sssY : 142091710 = 1048576 * 135 + 533950.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67sssY : 533950 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67sssY : 142091710 / 1048576 = 135.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67sssY E67sssY). Qed.
Lemma M67sssY : 142091710 mod 1048576 = 533950.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67sssY E67sssY). Qed.
Lemma E67sss : 533950 + 2 = 533952.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM67sss : 142091712 = S (S 142091710).
Proof.
  rewrite <- (ADD2S 142091710).
  rewrite (Nat.div_mod_eq 142091712 1048576) at 1.
  rewrite D67sssX, M67sssX.
  rewrite (Nat.div_mod_eq 142091710 1048576).
  rewrite D67sssY, M67sssY.
  rewrite <- Nat.add_assoc.
  rewrite (E67sss).
  reflexivity.
Qed.
Lemma REP67s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 142091710 ++ w
  = (1, 1) :: repeat (1, 2) 142091712 ++ w.
Proof. intro w. rewrite NUM67sss. reflexivity. Qed.
Lemma NUM67ts1 : 89375045 = S (S (S 89375042)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ts2 : 11731723 = S 11731722.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ts3 : 89375043 = S 89375042.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67sst : 11731723 = S (S 11731721).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11731721 ++ w
  = (1, 1) :: repeat (1, 2) 11731723 ++ w.
Proof. intro w. rewrite NUM67sst. reflexivity. Qed.
Lemma NUM67tt1 : 7258925 = S (S (S 7258922)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tt2 : 882755 = S 882754.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tt3 : 7258923 = S 7258922.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssu : 882755 = S (S 882753).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 882753 ++ w
  = (1, 1) :: repeat (1, 2) 882755 ++ w.
Proof. intro w. rewrite NUM67ssu. reflexivity. Qed.
Lemma NUM67tu1 : 471325 = S (S (S 471322)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tu2 : 170513 = S 170512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tu3 : 471323 = S 471322.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssv : 1895810 = S (S 1895808).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1895808 ++ w
  = (1, 1) :: repeat (1, 2) 1895810 ++ w.
Proof. intro w. rewrite NUM67ssv. reflexivity. Qed.
Lemma NUM67tv1 : 1223785 = S (S (S 1223782)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tv2 : 186700 = S 186699.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tv3 : 1223783 = S 1223782.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssw : 186700 = S (S 186698).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 186698 ++ w
  = (1, 1) :: repeat (1, 2) 186700 ++ w.
Proof. intro w. rewrite NUM67ssw. reflexivity. Qed.
Lemma NUM67tw1 : 56163 = S (S (S 56160)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tw2 : 33023 = S 33022.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tw3 : 56161 = S 56160.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssx : 25165240 = S (S 25165238).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 25165238 ++ w
  = (1, 1) :: repeat (1, 2) 25165240 ++ w.
Proof. intro w. rewrite NUM67ssx. reflexivity. Qed.
Lemma NUM67tx1 : 16373729 = S (S (S 16373726)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tx2 : 2325376 = S 2325375.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tx3 : 16373727 = S 16373726.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssy : 2325376 = S (S 2325374).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2325374 ++ w
  = (1, 1) :: repeat (1, 2) 2325376 ++ w.
Proof. intro w. rewrite NUM67ssy. reflexivity. Qed.
Lemma NUM67ty1 : 219723 = S (S (S 219720)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ty2 : 6015 = S 6014.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ty3 : 219721 = S 219720.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssz : 4770822 = S (S 4770820).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4770820 ++ w
  = (1, 1) :: repeat (1, 2) 4770822 ++ w.
Proof. intro w. rewrite NUM67ssz. reflexivity. Qed.
Lemma NUM67tz1 : 2387528 = S (S (S 2387525)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tz2 : 37633 = S 37632.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67tz3 : 2387526 = S 2387525.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67ssaa : 334928 = S (S 334926).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP67aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 334926 ++ w
  = (1, 1) :: repeat (1, 2) 334928 ++ w.
Proof. intro w. rewrite NUM67ssaa. reflexivity. Qed.
Lemma NUM67taa1 : 198217 = S (S (S 198214)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67taa2 : 50795 = S 50794.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67taa3 : 198215 = S 198214.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
