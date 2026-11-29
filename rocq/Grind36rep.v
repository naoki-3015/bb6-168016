Require Import List Arith Lia.
Require Import Grind36h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE68 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen68.py).   *)
Lemma E68ssaX : 23522070580 = 1048576 * 22432 + 413748.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68ssaX : 413748 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68ssaX : 23522070580 / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68ssaX E68ssaX). Qed.
Lemma M68ssaX : 23522070580 mod 1048576 = 413748.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68ssaX E68ssaX). Qed.
Lemma E68ssaY : 23522070578 = 1048576 * 22432 + 413746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68ssaY : 413746 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68ssaY : 23522070578 / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68ssaY E68ssaY). Qed.
Lemma M68ssaY : 23522070578 mod 1048576 = 413746.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68ssaY E68ssaY). Qed.
Lemma E68ssa : 413746 + 2 = 413748.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM68ssa : 23522070580 = S (S 23522070578).
Proof.
  rewrite <- (ADD2S 23522070578).
  rewrite (Nat.div_mod_eq 23522070580 1048576) at 1.
  rewrite D68ssaX, M68ssaX.
  rewrite (Nat.div_mod_eq 23522070578 1048576).
  rewrite D68ssaY, M68ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E68ssa).
  reflexivity.
Qed.
Lemma REP68a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 23522070578 ++ w
  = (1, 1) :: repeat (1, 2) 23522070580 ++ w.
Proof. intro w. rewrite NUM68ssa. reflexivity. Qed.
Lemma NUM68ta1 : 13187741965 = S (S (S 13187741962)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ta2 : 3801089625 = S 3801089624.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ta3 : 13187741963 = S 13187741962.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E68ssbX : 3801089625 = 1048576 * 3625 + 1625.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68ssbX : 1625 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68ssbX : 3801089625 / 1048576 = 3625.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68ssbX E68ssbX). Qed.
Lemma M68ssbX : 3801089625 mod 1048576 = 1625.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68ssbX E68ssbX). Qed.
Lemma E68ssbY : 3801089623 = 1048576 * 3625 + 1623.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68ssbY : 1623 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68ssbY : 3801089623 / 1048576 = 3625.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68ssbY E68ssbY). Qed.
Lemma M68ssbY : 3801089623 mod 1048576 = 1623.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68ssbY E68ssbY). Qed.
Lemma E68ssb : 1623 + 2 = 1625.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM68ssb : 3801089625 = S (S 3801089623).
Proof.
  rewrite <- (ADD2S 3801089623).
  rewrite (Nat.div_mod_eq 3801089625 1048576) at 1.
  rewrite D68ssbX, M68ssbX.
  rewrite (Nat.div_mod_eq 3801089623 1048576).
  rewrite D68ssbY, M68ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E68ssb).
  reflexivity.
Qed.
Lemma REP68b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3801089623 ++ w
  = (1, 1) :: repeat (1, 2) 3801089625 ++ w.
Proof. intro w. rewrite NUM68ssb. reflexivity. Qed.
Lemma NUM68tb1 : 2024837306 = S (S (S 2024837303)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tb2 : 194603524 = S 194603523.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tb3 : 2024837304 = S 2024837303.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E68sscX : 194603524 = 1048576 * 185 + 616964.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68sscX : 616964 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68sscX : 194603524 / 1048576 = 185.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68sscX E68sscX). Qed.
Lemma M68sscX : 194603524 mod 1048576 = 616964.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68sscX E68sscX). Qed.
Lemma E68sscY : 194603522 = 1048576 * 185 + 616962.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68sscY : 616962 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68sscY : 194603522 / 1048576 = 185.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68sscY E68sscY). Qed.
Lemma M68sscY : 194603522 mod 1048576 = 616962.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68sscY E68sscY). Qed.
Lemma E68ssc : 616962 + 2 = 616964.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM68ssc : 194603524 = S (S 194603522).
Proof.
  rewrite <- (ADD2S 194603522).
  rewrite (Nat.div_mod_eq 194603524 1048576) at 1.
  rewrite D68sscX, M68sscX.
  rewrite (Nat.div_mod_eq 194603522 1048576).
  rewrite D68sscY, M68sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E68ssc).
  reflexivity.
Qed.
Lemma REP68c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 194603522 ++ w
  = (1, 1) :: repeat (1, 2) 194603524 ++ w.
Proof. intro w. rewrite NUM68ssc. reflexivity. Qed.
Lemma NUM68tc1 : 34706888 = S (S (S 34706885)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tc2 : 5914039 = S 5914038.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tc3 : 34706886 = S 34706885.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssd : 5914039 = S (S 5914037).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5914037 ++ w
  = (1, 1) :: repeat (1, 2) 5914039 ++ w.
Proof. intro w. rewrite NUM68ssd. reflexivity. Qed.
Lemma NUM68td1 : 766483 = S (S (S 766480)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68td2 : 450144 = S 450143.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68td3 : 766481 = S 766480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E68sseX : 389207052 = 1048576 * 371 + 185356.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68sseX : 185356 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68sseX : 389207052 / 1048576 = 371.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68sseX E68sseX). Qed.
Lemma M68sseX : 389207052 mod 1048576 = 185356.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68sseX E68sseX). Qed.
Lemma E68sseY : 389207050 = 1048576 * 371 + 185354.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68sseY : 185354 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68sseY : 389207050 / 1048576 = 371.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68sseY E68sseY). Qed.
Lemma M68sseY : 389207050 mod 1048576 = 185354.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68sseY E68sseY). Qed.
Lemma E68sse : 185354 + 2 = 185356.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM68sse : 389207052 = S (S 389207050).
Proof.
  rewrite <- (ADD2S 389207050).
  rewrite (Nat.div_mod_eq 389207052 1048576) at 1.
  rewrite D68sseX, M68sseX.
  rewrite (Nat.div_mod_eq 389207050 1048576).
  rewrite D68sseY, M68sseY.
  rewrite <- Nat.add_assoc.
  rewrite (E68sse).
  reflexivity.
Qed.
Lemma REP68e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 389207050 ++ w
  = (1, 1) :: repeat (1, 2) 389207052 ++ w.
Proof. intro w. rewrite NUM68sse. reflexivity. Qed.
Lemma NUM68te1 : 217482331 = S (S (S 217482328)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68te2 : 12594563 = S 12594562.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68te3 : 217482329 = S 217482328.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssf : 12594563 = S (S 12594561).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 12594561 ++ w
  = (1, 1) :: repeat (1, 2) 12594563 ++ w.
Proof. intro w. rewrite NUM68ssf. reflexivity. Qed.
Lemma NUM68tf1 : 6364183 = S (S (S 6364180)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tf2 : 65401 = S 65400.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tf3 : 6364181 = S 6364180.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssg : 286716 = S (S 286714).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 286714 ++ w
  = (1, 1) :: repeat (1, 2) 286716 ++ w.
Proof. intro w. rewrite NUM68ssg. reflexivity. Qed.
Lemma NUM68tg1 : 158466 = S (S (S 158463)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tg2 : 15369 = S 15368.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tg3 : 158464 = S 158463.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssh : 573436 = S (S 573434).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 573434 ++ w
  = (1, 1) :: repeat (1, 2) 573436 ++ w.
Proof. intro w. rewrite NUM68ssh. reflexivity. Qed.
Lemma NUM68th1 : 341803 = S (S (S 341800)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68th2 : 72763 = S 72762.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68th3 : 341801 = S 341800.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssi : 1343150 = S (S 1343148).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1343148 ++ w
  = (1, 1) :: repeat (1, 2) 1343150 ++ w.
Proof. intro w. rewrite NUM68ssi. reflexivity. Qed.
Lemma NUM68ti1 : 718966 = S (S (S 718963)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ti2 : 75258 = S 75257.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ti3 : 718964 = S 718963.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssj : 180386 = S (S 180384).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 180384 ++ w
  = (1, 1) :: repeat (1, 2) 180386 ++ w.
Proof. intro w. rewrite NUM68ssj. reflexivity. Qed.
Lemma NUM68tj1 : 90731 = S (S (S 90728)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tj2 : 4365 = S 4364.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tj3 : 90729 = S 90728.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssk : 26753484 = S (S 26753482).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 26753482 ++ w
  = (1, 1) :: repeat (1, 2) 26753484 ++ w.
Proof. intro w. rewrite NUM68ssk. reflexivity. Qed.
Lemma NUM68tk1 : 15280867 = S (S (S 15280864)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tk2 : 1550823 = S 1550822.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tk3 : 15280865 = S 15280864.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssl : 1550823 = S (S 1550821).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1550821 ++ w
  = (1, 1) :: repeat (1, 2) 1550823 ++ w.
Proof. intro w. rewrite NUM68ssl. reflexivity. Qed.
Lemma NUM68tl1 : 390357 = S (S (S 390354)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tl2 : 220180 = S 220179.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tl3 : 390355 = S 390354.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssm : 3492006 = S (S 3492004).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3492004 ++ w
  = (1, 1) :: repeat (1, 2) 3492006 ++ w.
Proof. intro w. rewrite NUM68ssm. reflexivity. Qed.
Lemma NUM68tm1 : 1771003 = S (S (S 1771000)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tm2 : 23166 = S 23165.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tm3 : 1771001 = S 1771000.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssn : 209588 = S (S 209586).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 209586 ++ w
  = (1, 1) :: repeat (1, 2) 209588 ++ w.
Proof. intro w. rewrite NUM68ssn. reflexivity. Qed.
Lemma NUM68tn1 : 125321 = S (S (S 125318)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tn2 : 26611 = S 26610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tn3 : 125319 = S 125318.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68sso : 491276 = S (S 491274).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 491274 ++ w
  = (1, 1) :: repeat (1, 2) 491276 ++ w.
Proof. intro w. rewrite NUM68sso. reflexivity. Qed.
Lemma NUM68to1 : 262814 = S (S (S 262811)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68to2 : 32076 = S 32075.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68to3 : 262812 = S 262811.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E68sspX : 58702176 = 1048576 * 55 + 1030496.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68sspX : 1030496 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68sspX : 58702176 / 1048576 = 55.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68sspX E68sspX). Qed.
Lemma M68sspX : 58702176 mod 1048576 = 1030496.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68sspX E68sspX). Qed.
Lemma E68sspY : 58702174 = 1048576 * 55 + 1030494.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68sspY : 1030494 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68sspY : 58702174 / 1048576 = 55.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68sspY E68sspY). Qed.
Lemma M68sspY : 58702174 mod 1048576 = 1030494.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68sspY E68sspY). Qed.
Lemma E68ssp : 1030494 + 2 = 1030496.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM68ssp : 58702176 = S (S 58702174).
Proof.
  rewrite <- (ADD2S 58702174).
  rewrite (Nat.div_mod_eq 58702176 1048576) at 1.
  rewrite D68sspX, M68sspX.
  rewrite (Nat.div_mod_eq 58702174 1048576).
  rewrite D68sspY, M68sspY.
  rewrite <- Nat.add_assoc.
  rewrite (E68ssp).
  reflexivity.
Qed.
Lemma REP68p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 58702174 ++ w
  = (1, 1) :: repeat (1, 2) 58702176 ++ w.
Proof. intro w. rewrite NUM68ssp. reflexivity. Qed.
Lemma NUM68tp1 : 33758176 = S (S (S 33758173)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tp2 : 4474562 = S 4474561.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tp3 : 33758174 = S 33758173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssq : 4474562 = S (S 4474560).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4474560 ++ w
  = (1, 1) :: repeat (1, 2) 4474562 ++ w.
Proof. intro w. rewrite NUM68ssq. reflexivity. Qed.
Lemma NUM68tq1 : 550297 = S (S (S 550294)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tq2 : 158739 = S 158738.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tq3 : 550295 = S 550294.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssr : 9181944 = S (S 9181942).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9181942 ++ w
  = (1, 1) :: repeat (1, 2) 9181944 ++ w.
Proof. intro w. rewrite NUM68ssr. reflexivity. Qed.
Lemma NUM68tr1 : 4792044 = S (S (S 4792041)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tr2 : 202466 = S 202465.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tr3 : 4792042 = S 4792041.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68sss : 202466 = S (S 202464).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 202464 ++ w
  = (1, 1) :: repeat (1, 2) 202466 ++ w.
Proof. intro w. rewrite NUM68sss. reflexivity. Qed.
Lemma NUM68ts1 : 24699 = S (S (S 24696)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ts2 : 15629 = S 15628.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ts3 : 24697 = S 24696.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68sst : 429634 = S (S 429632).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 429632 ++ w
  = (1, 1) :: repeat (1, 2) 429634 ++ w.
Proof. intro w. rewrite NUM68sst. reflexivity. Qed.
Lemma NUM68tt1 : 218095 = S (S (S 218092)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tt2 : 1715 = S 1714.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tt3 : 218093 = S 218092.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68ssu : 926438 = S (S 926436).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP68u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 926436 ++ w
  = (1, 1) :: repeat (1, 2) 926438 ++ w.
Proof. intro w. rewrite NUM68ssu. reflexivity. Qed.
Lemma NUM68tu1 : 513694 = S (S (S 513691)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tu2 : 44241 = S 44240.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM68tu3 : 513692 = S 513691.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
